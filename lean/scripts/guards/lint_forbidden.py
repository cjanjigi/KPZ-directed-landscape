#!/usr/bin/env python3
"""Forbidden-construct lint over masked Lean code (landing-guards.md, section 2).

Scope: EVERY `.lean` file under the package root except the top-level directories `.lake/`,
`source/` and `.git/` (plus `lakefile.lean` itself, which is linted for forbidden
options).  The scope is not derived from the lakefile, so a new or indented `lean_lib` cannot hide a
file.  A `lean_lib` that could reach an excluded directory (srcDir/roots/globs outside the project
root) is itself a violation (see `lakefile_violations`; `check_lakefile.py` additionally pins the
lakefile hash).

Comments and string/char literals are masked first by a real tokenizer (`mask`): guillemet
identifiers, nested block comments, doc comments, raw strings and string interpolation (the
`{expr}` parts of every string literal are linted as code) are handled.  When the tokenizer is not
confident (unterminated comment/string, unbalanced interpolation, unknown quote) the file is
reported `unlintable` -- the lint fails closed.  A `'` is a char-literal opener exactly where Lean's
tokenizer would open one: not after an identifier character (`h'`, `x''`), not as `''` (set image
`f '' s`), and not after a symbol Mathlib glues to `'` (`∑'`, `∏'`, `⨆'`, ...).
"""
from __future__ import annotations

import argparse
import bisect
import json
import os
import re
import sys
from pathlib import Path
from typing import Any

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from common import (COMPARATOR_SOURCES, changed_files, comparator_fixed_paths,  # noqa: E402
                    comparator_lakefile_blocks, comparator_sorry_span, comparator_stanza_ok,
                    comparator_unknown_sources)
from check_frozen_anchors import Guard, is_bootstrap_manifest  # noqa: E402
from check_lean_modules import has_module_header  # noqa: E402

MAX_LINES = 1000
EXCLUDED_TOP = {".git", "source", ".lake"}

# --------------------------------------------------------------------------- masking


class Unlintable(Exception):
    """The masker could not tokenize the text confidently."""

    def __init__(self, offset: int, reason: str) -> None:
        super().__init__(f"{reason}@{offset}")
        self.offset, self.reason = offset, reason


_CHAR = re.compile(r"'(?:\\(?:x[0-9a-fA-F]{2}|u\{[0-9a-fA-F]+\}|u[0-9a-fA-F]{4}|.)|[^\\'\n])'")
_RAW = re.compile(r'r(#*)"')
# Fast-path scanners (exact): `code` can only branch at one of these characters ('-' for "--",
# '/' for "/-", guillemet, 'r' for a raw string, quotes, braces); every other position is a plain
# `i += 1`, so jumping to the next candidate is the same walk.  Likewise inside block comments
# (only "/-" / "-/" change state; "/-" is tested first at a position, as in the char loop) and
# inside strings (only backslash, "{" and the closing quote).
_NONNL = re.compile(r"[^\n]")
_CODE_CAND = re.compile("[-/\u00abr\"'{}]")
_NEST = re.compile(r"/-|-/")
_STR_CAND = re.compile(r'[\\{"]')


def _identish(ch: str) -> bool:
    """Lean `isIdRest` (approximately): a `'` right after such a char continues an identifier
    (`h'`, `x''`, `ι'`, `℘'`, `Σₗ'`), it never opens a char literal."""
    if ch.isalnum() or ch in "_'!?":
        return True
    o = ord(ch) if len(ch) == 1 else 0
    return (0x2080 <= o <= 0x209C or 0x1D62 <= o <= 0x1D6A or o == 0x2C7C  # Lean subscript alnum
            or 0x2100 <= o <= 0x214F or 0x1D49C <= o <= 0x1D59F          # letterlike, math script
            or (0x3B1 <= o <= 0x3C9 and o != 0x3BB) or (0x391 <= o <= 0x3A9 and o not in (0x3A0, 0x3A3))
            or 0x3CA <= o <= 0x3FB or 0x1F00 <= o <= 0x1FFE)               # Greek / Coptic


# Symbols that Mathlib notation glues to a following `'` as one token (`∑'`, `∏'`, `∀'`, `∃'`, `∇'`, `⟧'`,
# `⨆'`, `⨅'`).  Lean's tokenizer takes the longest token-table match, so there the `'` is not a char literal.
_PRIMED_SYMBOLS = frozenset("\u2211\u220f\u2200\u2203\u2207\u27e7\u2a06\u2a05")


class _Masker:
    def __init__(self, text: str, keep_strings: bool, keep_guillemets: bool) -> None:
        self.text, self.size = text, len(text)
        self.out = list(text)
        self.keep_strings, self.keep_guillemets = keep_strings, keep_guillemets

    def blank(self, a: int, b: int) -> None:
        # Same result as blanking each non-newline cell: out[k] == "\n" iff text[k] == "\n"
        # (no write creates or removes a newline; guillemet interiors never contain one).
        if a < b:
            self.out[a:b] = _NONNL.sub(" ", self.text[a:b])

    def code(self, i: int, until_brace: bool) -> int:
        """Scan code from `i`; with `until_brace`, stop after the `}` closing an interpolation."""
        text, size, depth = self.text, self.size, 0
        while i < size:
            cand = _CODE_CAND.search(text, i)
            if cand is None:
                i = size
                break
            i = cand.start()
            c = text[i]
            if text.startswith("--", i):
                j = text.find("\n", i)
                j = size if j < 0 else j
                self.blank(i, j)
                i = j
            elif text.startswith("/-", i):
                start, level, i = i, 1, i + 2
                while i < size and level:
                    nest = _NEST.search(text, i)
                    if nest is None:
                        i = size
                        break
                    i = nest.start()
                    if text.startswith("/-", i):
                        level, i = level + 1, i + 2
                    else:
                        level, i = level - 1, i + 2
                if level:
                    raise Unlintable(start, "unterminated-block-comment")
                self.blank(start, i)
            elif c == "\u00ab":  # guillemet identifier: never a string/comment opener
                j = text.find("\u00bb", i + 1)
                if j < 0 or "\n" in text[i:j]:
                    raise Unlintable(i, "unterminated-guillemet")
                if not self.keep_guillemets:
                    self.out[i + 1:j] = "_" * (j - i - 1)
                i = j + 1
            elif c == "r" and (i == 0 or not _identish(text[i - 1])) and _RAW.match(text, i):
                m = _RAW.match(text, i)
                closer = '"' + m.group(1)
                j = text.find(closer, m.end())
                if j < 0:
                    raise Unlintable(i, "unterminated-raw-string")
                j += len(closer)
                if not self.keep_strings:
                    self.blank(i, j)
                i = j
            elif c == '"':
                i = self.string(i)
            elif c == "'":
                if i and (_identish(text[i - 1]) or text[i - 1] in _PRIMED_SYMBOLS):
                    i += 1
                elif text.startswith("''", i):
                    # Lean (`tokenFn`): `'` opens a char literal only if the next char is not `'`;
                    # `''` is a token (set image `f '' s`, preimage notation), never a literal.
                    i += 2
                else:
                    m = _CHAR.match(text, i)
                    if not m:
                        raise Unlintable(i, "unrecognized-quote")
                    if not self.keep_strings:
                        self.blank(i, m.end())
                    i = m.end()
            elif until_brace and c == "{":
                depth += 1
                i += 1
            elif until_brace and c == "}":
                if depth == 0:
                    return i + 1
                depth -= 1
                i += 1
            else:
                i += 1
        if until_brace:
            raise Unlintable(i, "unbalanced-interpolation")
        return i

    def string(self, i: int) -> int:
        """Mask a string literal starting at `i`; `{...}` interpolations are scanned as code."""
        text, size = self.text, self.size
        start, i = i, i + 1
        seg = i  # start of the current literal segment
        while i < size:
            cand = _STR_CAND.search(text, i)
            if cand is None:
                i = size
                break
            i = cand.start()
            if text[i] == '"':
                break
            if text[i] == "\\":
                i += 2
            else:  # "{": interpolation
                if not self.keep_strings:
                    self.blank(seg, i + 1)
                i = self.code(i + 1, True)
                seg = i
        if i >= size:
            raise Unlintable(start, "unterminated-string")
        if not self.keep_strings:
            self.blank(start, start + 1)
            self.blank(seg, i + 1)
        return i + 1


def mask(text: str, keep_strings: bool = False, keep_guillemets: bool = False) -> str:
    """Blank comments (nested, incl. doc comments), string and char literals (incl. raw strings).
    Interpolated `{expr}` parts of strings stay visible as code.  Guillemet identifier interiors
    become `_` unless `keep_guillemets`.  Offsets and newlines are preserved.  Raises `Unlintable`
    when tokenization is not confident."""
    masker = _Masker(text, keep_strings, keep_guillemets)
    masker.code(0, False)
    return "".join(masker.out)


def name_views(masked_keep: str) -> tuple[str, str]:
    """Two views of comment/string-masked text in which guillemet-quoted names are read AS NAMES.
    `separate`: each `\u00ab` / `\u00bb` becomes a space (so `\u00abx\u00bbelab` is two tokens, offsets preserved);
    `joined`: the delimiters are deleted (so `\u00abdebug\u00bb.skipKernelTC` reads `debug.skipKernelTC`).
    Rules run on both; newlines are never inside guillemets, so line numbers agree."""
    return (re.sub("[\u00ab\u00bb]", " ", masked_keep), re.sub("[\u00ab\u00bb]", "", masked_keep))


# --------------------------------------------------------------------------- lakefile

_IDENT = r"(?:(?:[^\W\d]|_)[\w'!?]*|«[^»\n]+»)"
_NAME = rf"{_IDENT}(?:\.{_IDENT})*"
_BLOCK_STOP = re.compile(
    r"(?<![\w'.])(?:lean_lib|lean_exe|require|package|target|extern_lib|input_file|input_dir|"
    r"\w+_facet|script|post_update|meta|def|abbrev|open|import|namespace)(?![\w'])|@\[")


def _clean(name: str) -> str:
    return name.replace("«", "").replace("»", "")


def _components(name: str) -> list[str]:
    """Name components of a (possibly guillemet-quoted) dotted name, as Lean sees them."""
    return [m.group(0)[1:-1] if m.group(0).startswith("«") else m.group(0)
            for m in re.finditer(_IDENT, name)]


def _bracket_body(text: str, start: int) -> tuple[str, int]:
    """Text of the `[...]` whose `[` is at `start` (nesting aware) and the index after it."""
    depth, i = 0, start
    while i < len(text):
        if text[i] == "[":
            depth += 1
        elif text[i] == "]":
            depth -= 1
            if depth == 0:
                return text[start + 1:i], i + 1
        i += 1
    return text[start + 1:], len(text)


def lakefile_blocks(text: str) -> list[dict[str, Any]]:
    """Every `lean_lib` / `lean_exe` declaration, wherever it sits on its line.

    `{"kind", "name", "line", "prefixes", "explicit", "src_dir", "leftover"}`.  Parsed from the
    comment-masked text (strings kept), so a library hidden after a comment or indented is seen.
    `leftover` is non-empty when a roots/globs array holds anything but backtick names.
    """
    masked = mask(text, keep_strings=True, keep_guillemets=True)
    blocks: list[dict[str, Any]] = []
    for m in re.finditer(rf"(?<![\w'.])(lean_lib|lean_exe)\s+({_NAME})", masked):
        stop = _BLOCK_STOP.search(masked, m.end())
        body = masked[m.end(): stop.start() if stop else len(masked)]
        name = _clean(m.group(2))
        prefixes: list[str] = []
        explicit, leftover = False, []
        for key in re.finditer(r"(?<![\w'.])(roots|globs)\s*:=\s*#\[", body):
            explicit = True
            inner, _ = _bracket_body(body, key.end() - 1)
            prefixes += [_clean(p) for p in re.findall(rf"`({_NAME})", inner)]
            rest = re.sub(rf"`{_NAME}|\.(?:andSubmodules|submodules|one)|[,\s]", "", inner)
            if rest:
                leftover.append(rest)
        for key in re.finditer(rf"(?<![\w'.])root\s*:=\s*`({_NAME})", body):
            explicit = True
            prefixes.append(_clean(key.group(1)))
        if not explicit:
            prefixes.append(name)
        src = re.search(r'(?<![\w\'.])srcDir\s*:=\s*(?:"([^"\n]*)"|(\S+))', body)
        if src is None:
            src_dir = "."
        else:
            src_dir = src.group(1) if src.group(1) is not None else "<nonliteral:" + src.group(2) + ">"
        blocks.append({"kind": m.group(1), "name": name, "line": text.count("\n", 0, m.start()) + 1,
                       "prefixes": sorted(set(prefixes)), "explicit": explicit,
                       "src_dir": src_dir, "leftover": leftover})
    return blocks


def parse_lean_libs(lakefile_text: str) -> dict[str, dict[str, Any]]:
    """`{lib_name: {"prefixes": [dotted module prefixes], "src_dir": str}}` from lakefile.lean."""
    libs: dict[str, dict[str, Any]] = {}
    for b in lakefile_blocks(lakefile_text):
        if b["kind"] == "lean_lib":
            libs[b["name"]] = {"prefixes": b["prefixes"], "src_dir": b["src_dir"]}
    return libs


_LAKE_FORBIDDEN_STRINGS = re.compile(
    r"maxHeartbeats|synthInstance|maxRecDepth|(?<![\w'])debug\.|skipKernelTC|moreLeanArgs|"
    r"weakLeanArgs|moreServerOptions|(?<![\w'])plugins(?![\w'])|(?<![\w'])dynlibs(?![\w'])")
_LAKE_FORBIDDEN_COMMANDS = re.compile(
    r"(?<![\w'.])(lean_exe|target|extern_lib|input_file|input_dir|script|post_update|meta|"
    r"\w+_facet)(?![\w'])")


def line_of(text: str, offset: int) -> int:
    return text.count("\n", 0, offset) + 1


def lakefile_violations(text: str, allowed_roots: tuple[str, ...] | None = None) -> list[str]:
    """Policy violations in lakefile text, as `lakefile.lean:LINE:reason` strings.

    Forbidden: heartbeat/recursion/debug options (also inside strings, e.g. `-D...` args),
    arbitrary-code commands (`target`, `script`, `lean_exe`, facets, ...), any `srcDir` that is
    not `"."` or inside an allowed root, and any lib/roots/globs whose root is not an allowed root.
    """
    try:
        code_views = name_views(mask(text, keep_guillemets=True))
        full = mask(text, keep_strings=True, keep_guillemets=True)
        full_views = name_views(full)
        blocks = lakefile_blocks(text)
    except Unlintable as exc:
        return [f"lakefile.lean:{text.count(chr(10), 0, exc.offset) + 1}:unlintable:{exc.reason}"]
    if allowed_roots is None:
        allowed_roots = tuple(_components(b["name"])[0] for b in blocks if b["kind"] == "lean_lib")
    if not allowed_roots:
        return ["lakefile.lean:0:no-library-roots"]
    starts = [0] + [m.end() for m in re.finditer(r"\n", text)]

    def line(offset: int) -> int:
        return bisect.bisect_right(starts, offset)

    found: list[tuple[int, str]] = []
    for view in full_views:
        for m in _LAKE_FORBIDDEN_STRINGS.finditer(view):
            found.append((line_of(view, m.start()), "lakefile-forbidden-option:" + m.group(0)))
    for view in code_views:
        for m in _LAKE_FORBIDDEN_COMMANDS.finditer(view):
            found.append((line_of(view, m.start()), "lakefile-forbidden-command:" + m.group(1)))
        for rule, pattern in TOKEN_RULES:
            found.extend((line_of(view, m.start()), rule) for m in pattern.finditer(view))
        found.extend((line_of(view, off), rule) for off, rule in attribute_hits(view))
    for m in re.finditer(r'(?<![\w\'.])srcDir\s*:=\s*(?:"([^"\n]*)"|(\S+))', full):
        value = m.group(1)
        if value is None:
            found.append((line(m.start()), "lakefile-srcDir-nonliteral"))
            continue
        norm = os.path.normpath(value) if value else "."
        parts = norm.split(os.sep)
        if norm != "." and (norm.startswith("/") or ".." in parts or parts[0] not in allowed_roots):
            found.append((line(m.start()), f"lakefile-srcDir-outside-project:{value}"))
    violations = [f"lakefile.lean:{ln}:{rule}" for ln, rule in sorted(set(found))]
    touching = comparator_lakefile_blocks(text)
    if touching and not comparator_stanza_ok(text):
        violations.append(f"lakefile.lean:{touching[0]['line']}:lakefile-comparator-stanza "
                          "(the exact Comparator stanza must be the only block rooted at Comparator)")
    for b in blocks:
        for lib_prefix in b["prefixes"]:
            comps = _components(lib_prefix)
            if not comps or comps[0] not in allowed_roots:
                violations.append(f"lakefile.lean:{b['line']}:lakefile-root-outside-project:{b['kind']} "
                                  f"{b['name']} -> {lib_prefix}")
        for rest in b["leftover"]:
            violations.append(f"lakefile.lean:{b['line']}:lakefile-unparsed-roots:{rest}")
    return sorted(set(violations))


def project_libs(root: Path) -> dict[str, dict[str, Any]]:
    lakefile = root / "lakefile.lean"
    if not lakefile.is_file():
        raise SystemExit(f"environment error: {lakefile} not found")
    try:
        libs = parse_lean_libs(lakefile.read_text(encoding="utf-8"))
    except Unlintable as exc:
        raise SystemExit(f"environment error: lakefile.lean is unlintable ({exc.reason})")
    if not libs:
        raise SystemExit("environment error: no lean_lib found in lakefile.lean")
    return libs


def library_files(root: Path) -> list[Path]:
    """`.lean` files reachable from the library roots in lakefile.lean (superset of tracked and
    untracked files: found by walking the disk).  Used for the import graph; the lint itself uses
    `lint_files`, which does not depend on the lakefile."""
    root = root.resolve()
    candidates: set[Path] = set()
    for lib in project_libs(root).values():
        base = (root / lib["src_dir"]).resolve()
        for prefix in lib["prefixes"]:
            rel = Path(*_components(prefix))
            single = base / rel.parent / (rel.name + ".lean")
            if single.is_file():
                candidates.add(single)
            directory = base / rel
            if directory.is_dir():
                candidates.update(directory.rglob("*.lean"))
    return sorted(p for p in candidates if root in p.parents)


def lint_files(root: Path) -> tuple[list[Path], list[str]]:
    """Every `.lean` file under root except the top-level EXCLUDED_TOP directories, plus
    violations for symlinked directories/files (which could smuggle content past the walk)."""
    root = root.resolve()
    files: list[Path] = []
    problems: list[str] = []
    for dirpath, dirnames, filenames in os.walk(root, followlinks=False):
        here = Path(dirpath)
        if here == root:
            dirnames[:] = [d for d in dirnames if d not in EXCLUDED_TOP]
        for d in list(dirnames):
            if (here / d).is_symlink():
                problems.append(f"{(here / d).relative_to(root)}:0:symlinked-directory")
                dirnames.remove(d)
        for name in filenames:
            if not name.endswith(".lean"):
                continue
            path = here / name
            if path.is_symlink():
                problems.append(f"{path.relative_to(root)}:0:symlinked-lean-file")
                continue
            files.append(path)
    return sorted(files), sorted(problems)


# --------------------------------------------------------------------------- rules

def _tok(words: str) -> re.Pattern[str]:
    return re.compile(r"(?<![\w'])(?:" + words + r")(?![\w'])")


TOKEN_RULES: list[tuple[str, re.Pattern[str]]] = [
    ("axiom", _tok("axiom")),
    ("elab", _tok("elab")),
    ("elab_rules", _tok("elab_rules")),
    ("macro", _tok("macro")),
    ("macro_rules", _tok("macro_rules")),
    ("syntax", _tok("syntax")),
    ("declare_syntax_cat", _tok("declare_syntax_cat")),
    ("initialize", _tok("initialize|builtin_initialize")),
    ("run_cmd", _tok("run_cmd")),
    ("run_elab", _tok("run_elab")),
    ("run_meta", _tok("run_meta")),
    ("run_tac", _tok("run_tac")),
    ("by_elab", _tok("by_elab")),
    ("addDecl", _tok("addDecl")),
    ("set_option_debug", re.compile(r"\bset_option\s+debug\.")),
    # build-time code execution / environment extension (audit 2)
    ("eval_command", re.compile(r"#(?:eval!?|exec|guard_msgs|guard_expr|guard)(?![\w'])")),
    ("simproc", _tok("simproc|dsimproc|simproc_decl|dsimproc_decl")),
    ("meta", re.compile(r"(?<![\w'.])meta(?![\w'])")),
    ("declare_", re.compile(r"(?<![\w'.])declare_[\w']*")),
    ("register_", re.compile(r"(?<![\w'.])register_[\w']*")),
    ("builtin_", re.compile(r"(?<![\w'.])builtin_[\w']*")),
    ("profiler_output", _tok("profiler\\.output")),
    ("maxHeartbeats", _tok("maxHeartbeats")),
    ("maxRecDepth", _tok("maxRecDepth")),
    ("implemented_by", _tok("implemented_by")),
    ("extern", _tok("extern")),
    ("unsafe", _tok("unsafe")),
    ("opaque", _tok("opaque")),
    ("native_decide", _tok("native_decide")),
    ("ofReduceBool", _tok("ofReduceBool|reduceBool|reduceNat")),
    ("admit", _tok("admit")),
    ("sorryAx", _tok("sorryAx")),
]
SORRY = _tok("sorry")

# Literal prefilter (exact): every match of a rule's pattern contains at least one of these
# substrings (read off the pattern: each alternative has the literal as a mandatory part), so a
# view containing none of them has no match and the regex scan is skipped.  `in` is a C substring
# search; the rule regexes start with a lookbehind, which defeats sre's literal-prefix search and
# makes each scan visit every position (271 s of 449 s profiled, 4550 files).  A rule missing
# from this table is always scanned (fail safe).
RULE_LITERALS: dict[str, tuple[str, ...]] = {
    "axiom": ("axiom",), "elab": ("elab",), "elab_rules": ("elab_rules",), "macro": ("macro",),
    "macro_rules": ("macro_rules",), "syntax": ("syntax",), "declare_syntax_cat": ("declare_syntax_cat",),
    "initialize": ("initialize",), "run_cmd": ("run_cmd",), "run_elab": ("run_elab",),
    "run_meta": ("run_meta",), "run_tac": ("run_tac",), "by_elab": ("by_elab",), "addDecl": ("addDecl",),
    "set_option_debug": ("set_option",), "eval_command": ("#eval", "#exec", "#guard"),
    "simproc": ("simproc",), "meta": ("meta",), "declare_": ("declare_",), "register_": ("register_",),
    "builtin_": ("builtin_",), "profiler_output": ("profiler.output",), "maxHeartbeats": ("maxHeartbeats",),
    "maxRecDepth": ("maxRecDepth",), "implemented_by": ("implemented_by",), "extern": ("extern",),
    "unsafe": ("unsafe",), "opaque": ("opaque",), "native_decide": ("native_decide",),
    "ofReduceBool": ("ofReduceBool", "reduceBool", "reduceNat"),
    "admit": ("admit",), "sorryAx": ("sorryAx",),
}


def _may_match(rule: str, view: str) -> bool:
    lits = RULE_LITERALS.get(rule)
    return lits is None or any(lit in view for lit in lits)

BAD_ATTRS = re.compile(
    r"(?<![\w'])(?:[\w'.]*\.)?(command_elab|term_elab|tactic|macro|app_unexpander|delab|"
    r"builtin_[\w']*|init|export|extern|implemented_by|unsafe|csimp|env_extension|norm_num|positivity|"
    r"simproc|dsimproc|[\w']*_elab|[\w']*_parser|[\w']*_unexpander|code_action_provider|"
    r"command_code_action|server_rpc_method)(?![\w'])")
ATTR_OPEN = re.compile(r"@\[|(?<![\w'])attribute\s*\[")
_BRACKET = re.compile(r"[\[\]]")


def attribute_hits(masked: str) -> list[tuple[int, str]]:
    hits: list[tuple[int, str]] = []
    size = len(masked)
    for m in ATTR_OPEN.finditer(masked):
        start, depth, i = m.end(), 1, m.end()
        while i < size and depth:  # only brackets change depth: jump between them (exact)
            b = _BRACKET.search(masked, i)
            if b is None:
                i = size
                break
            depth += 1 if masked[b.start()] == "[" else -1
            i = b.start() + 1
        segment = masked[start:i]
        for hit in BAD_ATTRS.finditer(segment):
            hits.append((start + hit.start(), "attr:" + hit.group(1)))
    return hits


def manifest_authorization(root: Path, data: Any) -> tuple[dict[Path, set[tuple[int, int]]], list[str]]:
    """Authorized bare-`sorry` spans from DRAFT_SORRY anchors, via check_frozen_anchors logic.
    Any manifest problem authorizes nothing (fail closed)."""
    errors: list[str] = []
    if not isinstance(data, dict) or not isinstance(data.get("anchors"), list):
        return {}, ["manifest: expected object with `anchors` array"]
    limits = data.get("seal_limits")
    if not (isinstance(limits, dict) and isinstance(limits.get("max_body_lines"), int)
            and isinstance(limits.get("max_body_bytes"), int)):
        return {}, ["manifest: invalid seal_limits"]
    if data.get("schema_version") != 1 or (data.get("manifest_state") != "AUTHOR_APPROVED"
                                           and not is_bootstrap_manifest(data)):
        return {}, ["manifest: schema_version must be 1 and manifest_state AUTHOR_APPROVED "
                    "(or DRAFT with no anchors: the bootstrap state)"]
    guard = Guard(root)
    paths: set[str] = set()
    exports: set[str] = set()
    ids: set[str] = set()
    for number, anchor in enumerate(data["anchors"]):
        if not isinstance(anchor, dict):
            errors.append(f"manifest anchor[{number}]: expected object")
            continue
        guard.check_entry(anchor, number, paths, exports, ids, limits)
    errors.extend(f"manifest: {e}" for e in guard.errors)
    if errors:
        return {}, errors
    return guard.allowed_sorry, []


# Extra rules for the fixed Comparator files: `stop` repeats `sorry`, and `#exit` ends the file silently.
COMPARATOR_RULES: list[tuple[str, re.Pattern[str]]] = [
    ("stop", _tok("stop")),
    ("exit_command", re.compile(r"#exit(?![\w'])")),
]


def lint_text(text: str, rel: str, allowed: set[tuple[int, int]], is_lakefile: bool = False) -> list[str]:
    violations: list[str] = []
    if not is_lakefile:
        if not has_module_header(text):
            violations.append(f"{rel}:1:no-module-header")
        if len(text.splitlines()) > MAX_LINES:
            violations.append(f"{rel}:{MAX_LINES + 1}:file-over-{MAX_LINES}-lines")
    try:
        views = name_views(mask(text, keep_guillemets=True))
    except Unlintable as exc:
        violations.append(f"{rel}:{text.count(chr(10), 0, exc.offset) + 1}:unlintable:{exc.reason}")
        return violations
    separate = views[0]  # offsets identical to the source: used for authorized-sorry spans
    starts = [0] + [m.end() for m in re.finditer(r"\n", separate)]

    def line(offset: int) -> int:
        return bisect.bisect_right(starts, offset)

    found: set[tuple[int, str]] = set()
    if "sorry" in separate:
        for m in SORRY.finditer(separate):
            if (m.start(), m.end()) not in allowed:
                found.add((line(m.start()), "sorry"))
    for view in views:
        if rel in COMPARATOR_SOURCES:
            for rule, pattern in COMPARATOR_RULES:
                found.update((line_of(view, m.start()), rule) for m in pattern.finditer(view))
        for rule, pattern in TOKEN_RULES:
            if _may_match(rule, view):
                found.update((line_of(view, m.start()), rule) for m in pattern.finditer(view))
        found.update((line_of(view, off), rule) for off, rule in attribute_hits(view))
    for ln, rule in sorted(found):
        violations.append(f"{rel}:{ln}:{rule}")
    return violations


def _lint_one(job: tuple[str, str, frozenset[tuple[int, int]], tuple[str, ...] | None]) -> list[str]:
    """The per-file body of `run` (a pure function of the file bytes, its relative path, its
    authorized sorry spans and the allowed roots), so files can be linted in worker processes."""
    rel, path, spans, allowed_roots = job
    try:
        text = Path(path).read_bytes().decode("utf-8")
    except UnicodeDecodeError:
        return [f"{rel}:0:not-utf8"]
    if rel == "lakefile.lean":
        return lint_text(text, rel, set(), is_lakefile=True) + lakefile_violations(text, allowed_roots)
    return lint_text(text, rel, set(spans))


def guard_jobs() -> int:
    try:
        return max(1, int(os.environ.get("GUARD_JOBS", "8")))
    except ValueError:
        return 8


def run(root: Path, manifest: Path, allowed_roots: tuple[str, ...] | None = None,
        changed: str | None = None) -> tuple[int, list[str], int]:
    root = root.resolve()
    try:
        data = json.loads(manifest.read_text(encoding="utf-8"))
    except (OSError, json.JSONDecodeError) as exc:
        return 1, [f"{manifest}:0:manifest-unreadable ({exc})"], 0
    allowed, merrors = manifest_authorization(root, data)
    violations = [f"{manifest}:0:{e}" for e in merrors]
    files, problems = lint_files(root)
    if changed is not None:
        # The Challenges (and their comparator.json) are always re-checked: an importer or an edited
        # comparator.json changes their authorization without touching them.
        selected = changed_files(root, changed) | {root / "lakefile.lean"} | comparator_fixed_paths(root)
        files = [path for path in files if path in selected]
    violations.extend(problems)
    violations.extend(f"{rel}:0:comparator-unknown-source" for rel in comparator_unknown_sources(root))
    jobs = []
    for path in files:
        spans = set(allowed.get(path, set()))
        span = comparator_sorry_span(root, path)
        if span is not None:
            spans.add(span)
        jobs.append((str(path.relative_to(root)), str(path), frozenset(spans), allowed_roots))
    workers = min(guard_jobs(), max(1, len(jobs) // 16))
    if workers == 1:
        results = list(map(_lint_one, jobs))
    else:
        import multiprocessing
        from concurrent.futures import ProcessPoolExecutor
        with ProcessPoolExecutor(workers, mp_context=multiprocessing.get_context("fork")) as pool:
            results = list(pool.map(_lint_one, jobs, chunksize=16))
    for found in results:  # any worker exception propagates: the layer exits non-zero (fail closed)
        violations.extend(found)
    if not (root / "lakefile.lean").is_file():
        violations.append("lakefile.lean:0:lakefile-missing")
    if (root / "lakefile.toml").exists():
        violations.append("lakefile.toml:0:second-lakefile")
    return (1 if violations else 0), sorted(set(violations)), len(files)


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--root", required=True, type=Path)
    parser.add_argument("--manifest", required=True, type=Path)
    parser.add_argument("--allowed-root", action="append", default=None,
                        help="override the library roots inferred from lakefile.lean")
    parser.add_argument("--changed", metavar="BASE", help="check only added or modified Lean files")
    args = parser.parse_args(argv)
    allowed_roots = tuple(args.allowed_root) if args.allowed_root else None
    manifest = args.manifest
    if not manifest.is_absolute() and (args.root / manifest).is_file():
        manifest = args.root / manifest
    code, violations, count = run(args.root, manifest, allowed_roots, args.changed)
    if violations:
        print("GUARD_FAIL lint_forbidden")
        for v in violations:
            print(v)
        return 1
    print("GUARD_OK lint_forbidden" if count else "GUARD_OK lint_forbidden (0 files)")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
