#!/usr/bin/env python3
"""Compare source-level public Lean declarations in modified library files."""
from __future__ import annotations

import argparse
import re
from pathlib import Path

from common import changed_files, old_text, revision
from check_lean_modules import has_module_header
from lint_forbidden import _IDENT, library_files, mask

NAME = rf"{_IDENT}(?:\.{_IDENT})*"
MODIFIERS = "public|private|protected|noncomputable|nonrec|scoped|local|unsafe|partial|meta"
DECLARATIONS = "theorem|lemma|def|abbrev|opaque|structure|class|inductive|instance"
COMMANDS = DECLARATIONS + (
    "|namespace|section|end|open|export|variable|universe|universes|include|omit|"
    "attribute|initialize|example|mutual|notation|infixl|infixr|infix|prefix|postfix|"
    "set_option|syntax|macro|elab|axiom|constant"
)
COMMAND = re.compile(
    rf"(?m)^(?P<indent>[ \t]*)(?:(?:open|set_option)\b[^\n]*?\bin\s+)*"
    rf"(?:@\[[^\]]*\]\s*)*"
    rf"(?P<mods>(?:(?:{MODIFIERS})\s+)*)"
    rf"(?P<kind>{COMMANDS})\b|(?m:^[ \t]*#\w+)"
)
NAME_AFTER = re.compile(rf"\s*({NAME})")
PRIORITY = re.compile(r"\s*\(\s*priority\s*:=\s*[^)]*\)")
TOKENS = re.compile(rf"{NAME}|[0-9][0-9A-Za-z_.]*|:=|=>|->|<-|::|\S")
BRACKETS = {"(": ")", "[": "]", "{": "}", "⟨": "⟩", "⦃": "⦄", "«": "»"}


def proof_offset(code: str, *, instance: bool = False) -> int:
    stack = []
    lets = 0
    equation = None
    for token in TOKENS.finditer(code):
        word = token[0]
        if word in BRACKETS:
            stack.append(BRACKETS[word])
        elif stack and word == stack[-1]:
            stack.pop()
        elif not stack:
            if word == "let":
                lets += 1
            elif word == ":=":
                if not lets:
                    return token.start()
                lets -= 1
            elif instance and word == "where":
                return token.start()
            elif word == "|" and equation is None:
                start = code.rfind("\n", 0, token.start()) + 1
                end = code.find("\n", token.end())
                if not code[start:token.start()].strip() and "=>" in code[token.end():end if end != -1 else len(code)]:
                    equation = token.start()
    return len(code) if equation is None else equation


def normalized(source: str, code: str) -> tuple[str, ...]:
    """Ignore layout in code, while retaining the exact spelling of literals."""
    # In the stripped view literals are blanked, while in source they remain.
    # A non-whitespace run beginning in a blanked cell is part of a literal.
    out = []
    i = 0
    while i < len(source):
        if source[i].isspace():
            i += 1
        elif code[i].isspace():
            start = i
            while i < len(source) and code[i].isspace():
                i += 1
            out.append(source[start:i].rstrip())
        else:
            token = TOKENS.match(code, i)
            out.append(token[0])
            i = token.end()
    return tuple(out)


def signatures(text: str) -> dict[str, tuple[str, ...]]:
    code = mask(text, keep_guillemets=True)
    source = mask(text, keep_strings=True, keep_guillemets=True)
    matches = list(COMMAND.finditer(code))
    baseline = min((len(m["indent"]) for m in matches if m["indent"] is not None), default=0)
    # Lean declarations within a mutual block may be indented under `mutual`.
    commands = []
    mutual_indent = None
    for match in matches:
        width = len(match["indent"] or "")
        if width == baseline:
            if match["kind"] == "mutual":
                mutual_indent = -1
            elif match["kind"] == "end":
                mutual_indent = None
            commands.append(match)
        elif mutual_indent is not None and (mutual_indent == -1 or width <= mutual_indent):
            mutual_indent = width
            commands.append(match)

    default_public = not has_module_header(text)
    scopes: list[tuple[str, bool | None]] = []
    result = {}
    for index, match in enumerate(commands):
        kind = match["kind"]
        modifiers = (match["mods"] or "").split()
        name_start = match.end()
        if kind == "instance" and (priority := PRIORITY.match(code, name_start)):
            name_start = priority.end()
        tail = NAME_AFTER.match(code, name_start)
        if kind == "class" and tail and tail[1] == "inductive":
            tail = NAME_AFTER.match(code, tail.end())
        name = tail[1] if tail else ""
        if kind == "namespace":
            scopes.append((name, None))
        elif kind == "section":
            scopes.append(("", True if "public" in modifiers else False if "private" in modifiers else None))
        elif kind == "mutual":
            scopes.append(("", None))
        elif kind == "end":
            if scopes:
                scopes.pop()
        elif kind in DECLARATIONS.split("|") and not {"private", "local"}.intersection(modifiers):
            public = next((visible for _, visible in reversed(scopes) if visible is not None), default_public)
            if not public and "public" not in modifiers:
                continue
            end = commands[index + 1].start() if index + 1 < len(commands) else len(code)
            if kind in {"theorem", "lemma"}:
                end = match.end() + proof_offset(code[match.end():end])
            if kind == "instance" and (not tail or code[tail.end():end].lstrip().startswith((":=", "where"))):
                head_end = match.end() + proof_offset(code[match.end():end], instance=True)
                name = "<instance " + " ".join(normalized(source[match.end():head_end],
                                                           code[match.end():head_end])) + ">"
            if not name:
                raise ValueError(f"cannot identify public {kind}")
            full_name = name.removeprefix("_root_.") if name.startswith("_root_.") else ".".join(
                [*(ns for ns, _ in scopes if ns), name]
            )
            signature = normalized(source[match.start():end], code[match.start():end])
            if full_name in result:
                raise ValueError(f"duplicate public declaration {full_name}")
            result[full_name] = signature
    return result


def classify(old: str, new: str) -> tuple[list[str], list[str]]:
    before, after = signatures(old), signatures(new)
    changed = sorted(name for name in before if before[name] != after.get(name))
    return changed, sorted(after.keys() - before.keys())


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--root", type=Path, default=Path.cwd())
    parser.add_argument("--changed", required=True, metavar="BASE")
    parser.add_argument("--forbid-breaking", action="store_true")
    args = parser.parse_args()
    root = args.root.resolve()
    base = revision(root, args.changed)
    files = set(library_files(root)) & changed_files(root, base, modified_only=True)
    breaking = False
    for path in sorted(files):
        try:
            changed, added = classify(old_text(root, base, path), path.read_text(encoding="utf-8"))
        except (ValueError, OSError) as exc:
            changed, added = [f"<unclassified: {exc}>"], []
        if changed:
            breaking = True
            status = "CHANGED/REMOVED " + " ".join(changed)
        elif added:
            status = "ADDED " + " ".join(added)
        else:
            status = "UNCHANGED"
        print(f"{path.relative_to(root)}: {status}")
    print("INTERFACE breaking" if breaking else "INTERFACE additive")
    return int(breaking and args.forbid_breaking)


if __name__ == "__main__":
    raise SystemExit(main())
