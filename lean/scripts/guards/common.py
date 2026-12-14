"""Git selection shared by the Lean landing guards."""
from __future__ import annotations

import json
import os
import re
import subprocess
from pathlib import Path


def git(root: Path, *args: str) -> bytes:
    return subprocess.check_output(["git", "-C", str(root), *args])


def revision(root: Path, ref: str) -> str:
    return git(root, "rev-parse", "--verify", "--end-of-options", ref + "^{commit}").decode().strip()


def changed_files(root: Path, base: str, *, modified_only: bool = False) -> set[Path]:
    """Select worktree additions and modifications, including untracked files."""
    ref = revision(root, base)
    statuses = "MT" if modified_only else "AMT"
    names = git(root, "diff", "--no-ext-diff", "--no-renames", "--relative",
                "--name-only", "-z", "--diff-filter=" + statuses, ref, "--", ".")
    if not modified_only:
        names += git(root, "ls-files", "-z", "--others", "--exclude-standard", "--", ".")
    return {root / os.fsdecode(name) for name in names.split(b"\0") if name}


def old_text(root: Path, commit: str, path: Path) -> str:
    prefix = os.fsdecode(git(root, "rev-parse", "--show-prefix")).removesuffix("\n")
    return git(root, "show", commit + ":" + prefix + path.relative_to(root).as_posix()).decode()


# --------------------------------------------------------------------------- Comparator Challenges
# A Comparator Challenge states its theorem with a bare `sorry` by design (the Solution proves it).
# The allow-list is fixed here, independent of the files in the tree being checked.
COMPARATOR_CHALLENGES: tuple[str, ...] = ()
# Everything below is derived from the tuple above (never from the tree).
COMPARATOR_KEYS: tuple[str, ...] = tuple(p.split("/")[1] for p in COMPARATOR_CHALLENGES)
COMPARATOR_SOURCES: tuple[str, ...] = tuple(
    f"Comparator/{k}/{n}.lean" for k in COMPARATOR_KEYS for n in ("Challenge", "SolutionBasic", "Solution"))
COMPARATOR_CONFIGS: tuple[str, ...] = tuple(f"Comparator/{k}/comparator.json" for k in COMPARATOR_KEYS)
# Module specs `Comparator/K/Name` as used by kernel_replay / axiom_sweep.
COMPARATOR_MODULE_SPECS: frozenset[str] = frozenset(p[: -len(".lean")] for p in COMPARATOR_SOURCES)
# The theorem each Challenge states: `theorem_names` of its comparator.json must equal this list exactly, and the
# single authorized `sorry` must lie in the body of that (last) declaration of the Challenge.
COMPARATOR_THEOREMS: dict[str, tuple[str, ...]] = {}
COMPARATOR_AXIOMS = frozenset({"propext", "Classical.choice", "Quot.sound"})
COMPARATOR_LIB_LINES = ("lean_lib «Comparator» where", "  globs := #[.submodules `Comparator]")
_LIB_START = re.compile(r"(?m)^lean_lib[ \t]+«Comparator»")
_DECL_KEYWORD = re.compile(
    r"(?m)^[ \t]*(?:@\[|(?:private|protected|noncomputable|public|meta|unsafe|partial|nonrec|scoped|local)\b|"
    r"(?:theorem|lemma|def|abbrev|instance|structure|class|inductive|opaque|axiom|example|namespace|section|"
    r"mutual|macro|macro_rules|syntax|elab|notation|infix|infixl|infixr|prefix|postfix|attribute|open|export|"
    r"variable|universe|set_option|initialize|builtin_initialize|deriving|import|module|end)\b)")
_ONLY_ENDS = re.compile(r"(?:\s|end(?:[ \t]+[^\s]+)?(?=\s|$))*\Z")
_IMPORT_ANY = re.compile(r"(?<![\w'.])import(?![\w'])\s+(?:all\s+)?([^\s]+)")


def comparator_fixed_paths(root: Path) -> set[Path]:
    """The fixed Challenges and their comparator.json: always re-checked in --changed mode."""
    return {root / rel for rel in (*COMPARATOR_CHALLENGES, *COMPARATOR_CONFIGS)}


def comparator_unknown_sources(root: Path) -> list[str]:
    """Every `.lean` file of the Comparator library that is not one of the fixed sources
    (also `Comparator.lean` itself).  Walks the disk, symlinks not followed."""
    found = []
    top = root / "Comparator.lean"
    if top.exists() or top.is_symlink():
        found.append("Comparator.lean")
    base = root / "Comparator"
    for dirpath, _dirs, files in os.walk(base, followlinks=False):
        for name in files:
            rel = (Path(dirpath) / name).relative_to(root).as_posix()
            if name.endswith(".lean") and rel not in COMPARATOR_SOURCES:
                found.append(rel)
    return sorted(found)


def comparator_exclusions(root: Path) -> frozenset[str]:
    """Module specs excluded from the whole-package sweep and replay: exactly the fixed modules.
    Fails closed (SystemExit) if any other Comparator source exists."""
    unknown = comparator_unknown_sources(root)
    if unknown:
        raise SystemExit("comparator: unexpected source outside the fixed Comparator modules (fail closed): "
                         + ", ".join(unknown))
    return COMPARATOR_MODULE_SPECS


def _no_duplicates(pairs: list[tuple[str, object]]) -> dict:
    out: dict = {}
    for key, value in pairs:
        if key in out:
            raise ValueError(f"duplicate JSON key {key!r}")
        out[key] = value
    return out


def load_json_strict(text: str):
    """`json.loads` that rejects duplicate object keys (ValueError)."""
    return json.loads(text, object_pairs_hook=_no_duplicates)


def _regular(path: Path) -> bool:
    return path.is_file() and not path.is_symlink()


def comparator_lakefile_blocks(text: str) -> list[dict]:
    """The lakefile blocks rooted at (or named) `Comparator`."""
    from lint_forbidden import _components, lakefile_blocks  # lazy: imports this module
    return [b for b in lakefile_blocks(text)
            if any(_components(x)[:1] == ["Comparator"] for x in (b["name"], *b["prefixes"]))]


def comparator_stanza_ok(text: str) -> bool:
    """The exact Comparator stanza is present and is the ONLY block rooted at Comparator.  The whole block (from
    its first line, nothing attached before it, to the next top-level line or the end of file) is the two lines."""
    from lint_forbidden import mask  # lazy: imports this module
    blocks = comparator_lakefile_blocks(text)
    if len(blocks) != 1 or blocks[0]["kind"] != "lean_lib":
        return False
    masked = mask(text, keep_guillemets=True)
    starts = list(_LIB_START.finditer(masked))
    if len(starts) != 1:
        return False
    before = [ln.rstrip() for ln in text[: starts[0].start()].splitlines() if ln.strip()]
    if before and (before[-1].startswith(("@[", "/--")) or (before[-1][0] not in " \t"
                                                            and before[-1].endswith(("]", "-/")))):
        return False  # an attribute or a doc comment attached to the lib
    block = []
    for ln in masked[starts[0].start():].splitlines():
        if block and ln[:1] not in ("", " ", "\t"):
            break
        block.append(ln.rstrip())
    while block and not block[-1]:
        block.pop()
    return tuple(block) == COMPARATOR_LIB_LINES


def comparator_sorry_span(root: Path, path: Path) -> tuple[int, int] | None:
    """The `(start, end)` offsets of the single `sorry` of `path` if it is an authorized Comparator Challenge,
    else None.  Uses lint_forbidden's lexer (raw strings, interpolation, nested comments), and the very
    token regexes lint_forbidden applies, so the count that is authorized is the count that is linted.
    Fails closed: any doubt gives None."""
    from lint_forbidden import SORRY, Unlintable, mask, name_views, _tok  # lazy: imports this module
    try:
        root = root.resolve()
        rel = path.relative_to(root).as_posix()
        if rel not in COMPARATOR_CHALLENGES or not _regular(root / rel):
            return None
        parts = rel.split("/")
        key = parts[1]
        challenge_module = ".".join(parts)[: -len(".lean")]
        solution_module = f"Comparator.{key}.Solution"
        config = root / "Comparator" / key / "comparator.json"
        if not _regular(config):
            return None
        data = load_json_strict(config.read_text(encoding="utf-8"))
        axioms = data.get("permitted_axioms")
        if not (isinstance(data, dict)
                and data.get("challenge_module") == challenge_module
                and data.get("solution_module") == solution_module != challenge_module
                and isinstance(axioms, list) and all(isinstance(a, str) for a in axioms)
                and set(axioms) <= COMPARATOR_AXIOMS
                and isinstance(data.get("theorem_names"), list)
                and tuple(data["theorem_names"]) == COMPARATOR_THEOREMS[key]
                and data.get("enable_nanoda") is True):
            return None
        lakefile = root / "lakefile.lean"
        if not _regular(lakefile) or not comparator_stanza_ok(lakefile.read_text(encoding="utf-8")):
            return None
        views = name_views(mask((root / rel).read_text(encoding="utf-8"), keep_guillemets=True))
        hits = list(SORRY.finditer(views[0]))
        if len(hits) != 1 or any(_tok("admit").search(view) for view in views):
            return None
        if not _sorry_in_last_theorem(views[0], COMPARATOR_THEOREMS[key][0].rsplit(".", 1)[-1], hits[0]):
            return None
        if _imports_module(root, challenge_module):
            return None
        return hits[0].start(), hits[0].end()
    except (OSError, ValueError, UnicodeDecodeError, AttributeError, TypeError, Unlintable):
        return None


def _sorry_in_last_theorem(masked: str, short: str, hit: re.Match) -> bool:
    """The only `theorem <short>` of the masked file is the last declaration: no declaration keyword between it
    and the sorry, and only `end`s after the sorry."""
    heads = list(re.finditer(r"(?m)^theorem[ \t]+" + re.escape(short) + r"(?![\w'.])", masked))
    if len(heads) != 1 or not heads[0].end() <= hit.start():
        return False
    if _DECL_KEYWORD.search(masked, heads[0].end(), hit.start()):
        return False
    return _ONLY_ENDS.match(masked, hit.end()) is not None


def comparator_sorry_authorized(root: Path, path: Path) -> bool:
    return comparator_sorry_span(root, path) is not None


def _imports_module(root: Path, module: str) -> bool:
    """Does any `.lean` file under root (including Comparator/ itself) import `module`?  Conservative:
    any `import [all] NAME` token in masked code, at any position, plus the header parser.  A file
    that cannot be lexed, or a symlink, counts as an importer."""
    from check_imports import parse_import_modules  # lazy: check_imports imports this module
    from lint_forbidden import Unlintable, mask
    target = tuple(module.split("."))
    for file in _lean_files(root):
        if file.is_symlink():
            return True
        text = file.read_text(encoding="utf-8")
        if module.rsplit(".", 1)[-1] not in text:
            continue
        try:
            for name in _IMPORT_ANY.findall(mask(text, keep_guillemets=True)):
                if name.replace("«", "").replace("»", "") == module:
                    return True
            if any(tuple(m) == target for _, m in parse_import_modules(text)):
                return True
        except Unlintable:
            return True
    return False


def _lean_files(root: Path):
    """Every `.lean` file under root, pruning `.lake` and `.git` during the walk (symlinked files included)."""
    for dirpath, dirs, files in os.walk(root):
        dirs[:] = [d for d in dirs if d not in (".lake", ".git")]
        for name in files:
            if name.endswith(".lean"):
                yield Path(dirpath) / name
