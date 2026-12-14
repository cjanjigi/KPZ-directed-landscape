#!/usr/bin/env python3
"""Check library imports against Lake roots, dependency sources and draft quarantine.

The archived lexer recognizes split, qualified and guillemet imports. Lean's
header parser independently checks the selected files using temporary search
stubs made from resolved sources, so restored build artifacts are unnecessary.
"""
from __future__ import annotations

import argparse
import json
import os
import re
import subprocess
import sys
import tempfile
try:
    import tomllib
except ImportError:  # Python 3.10: only the literal Lake library fields are needed.
    tomllib = None
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from typing import Callable

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from common import changed_files
from lint_forbidden import (_IDENT, Unlintable, _components, library_files,  # noqa: E402
                            mask, parse_lean_libs, project_libs)

CORE_ROOTS = {"Init", "Std", "Lean"}
# Campaign math code never needs the metaprogramming API; `import Lean`/`Lean.*`/`Qq`/`Lake` is refused
# (fail closed) even though lint_forbidden also bans the syntax that would use it.
META_ROOTS = {"Lean", "Qq", "Lake"}
# Project code may import its own modules, narrow Mathlib modules, and core Init/Std.
# Direct imports of Mathlib's transitive packages and the FPP campaign libraries are excluded.
FORBIDDEN_ROOTS = {"IsotropicVariance", "CurvatureVariance", "AhlbergHoffman", "AhlbergHoffmanTools",
                   "AhlbergHoffmanAudit", "Audit", "docs", "Batteries", "Aesop", "Plausible", "LeanSearchClient", "ImportGraph", "ProofWidgets", "Cli"}
FORBIDDEN_UMBRELLAS = {"Mathlib"}
_TOKEN = re.compile(rf"({_IDENT}(?:\.{_IDENT})*)|(\S)")
Module = tuple[str, ...]


class EnvironmentError_(Exception):
    pass


def parse_import_modules(text: str, *, header_only: bool = False) -> list[tuple[int, Module]]:
    """Parse the import header with the archived Lean-aware lexer."""
    if header_only:
        size = 512
        while size < len(text):
            # Snap to a newline so a split identifier cannot terminate a header.
            end = text.find("\n", size)
            if end == -1:
                break
            try:
                imports, complete = _header(mask(text[:end + 1], keep_guillemets=True))
                if complete:
                    return imports
            except Unlintable:
                # The window may end inside a comment or string.
                pass
            size = 2 * (end + 1)
    return _header(mask(text, keep_guillemets=True))[0]


def _header(masked: str) -> tuple[list[tuple[int, Module]], bool]:
    """Return imports and whether the first non-header token was seen."""
    # Tokens are produced lazily: the header grammar below only ever looks at a prefix of the token
    # stream (at most two tokens past the last import), and a line number is only computed for the
    # tokens it returns.  Same tokens, same lines as tokenizing the whole file (which was quadratic:
    # one `count` from offset 0 per token).
    stream = _TOKEN.finditer(masked)
    toks: list[tuple[int, str]] = []

    def have(k: int) -> bool:
        while len(toks) <= k:
            m = next(stream, None)
            if m is None:
                return False
            toks.append((m.start(), m.group(1) or m.group(2)))
        return True

    out: list[tuple[int, Module]] = []
    i = 0
    word = lambda k: toks[k][1] if have(k) else ""  # noqa: E731
    if word(i) == "module":
        i += 1
    if word(i) == "prelude":
        i += 1
    while True:
        j = i
        if word(j) == "public":
            j += 1
        if word(j) == "meta":
            j += 1
        if word(j) != "import":
            return out, have(j)
        j += 1
        if word(j) == "all":
            j += 1
        if not have(j):
            return out, False
        if not re.fullmatch(rf"{_IDENT}(?:\.{_IDENT})*", toks[j][1]):
            return out, True
        out.append((masked.count("\n", 0, toks[j][0]) + 1, tuple(_components(toks[j][1]))))
        i = j + 1


def parse_imports(text: str) -> list[tuple[int, str]]:
    """`(line, dotted module)` for every header import (guillemets removed)."""
    return [(line, ".".join(mod)) for line, mod in parse_import_modules(text)]


def literal_toml_libraries(text: str) -> list[dict]:
    """Read plain name/srcDir/roots/globs literals from Lake TOML on Python 3.10."""
    result = []
    for block in re.split(r"(?m)^\s*\[\[lean_lib\]\][ \t]*(?:#.*)?$", text)[1:]:
        block = re.split(r"(?m)^\s*\[", block, maxsplit=1)[0]
        fields = {}
        for match in re.finditer(r"(?m)^\s*(name|srcDir|roots|globs)\s*=\s*", block):
            rest = block[match.end():]
            try:
                fields[match[1]], _ = json.JSONDecoder().raw_decode(rest)
            except ValueError as exc:
                raise EnvironmentError_(f"unsupported Lake TOML literal for {match[1]}") from exc
        if "name" not in fields:
            raise EnvironmentError_("Lake TOML library has no literal name")
        result.append(fields)
    return result


def external_libraries(root: Path) -> dict[str, set[Path]]:
    manifest = json.loads((root / "lake-manifest.json").read_text(encoding="utf-8"))
    packages = manifest["packages"]
    if not isinstance(packages, list):
        raise EnvironmentError_("lake-manifest.json: packages must be an array")
    result: dict[str, set[Path]] = {}
    pkg_dir = root / manifest.get("packagesDir", ".lake/packages")
    for pkg in packages:
        directory = pkg_dir / pkg["name"] / (pkg.get("subDir") or "")
        lean_file, toml_file = directory / "lakefile.lean", directory / "lakefile.toml"
        if lean_file.is_file():
            libs = parse_lean_libs(lean_file.read_text(encoding="utf-8"))
        elif toml_file.is_file():
            text = toml_file.read_text(encoding="utf-8")
            entries = tomllib.loads(text).get("lean_lib", []) if tomllib else literal_toml_libraries(text)
            libs = {lib["name"]: {"src_dir": lib.get("srcDir", "."),
                                  "prefixes": lib.get("roots", []) + lib.get("globs", [])}
                    for lib in entries}
        else:
            libs = {}
        if not libs:
            raise EnvironmentError_(f"environment not resolved: no libraries in package {directory}")
        for name, lib in libs.items():
            for prefix in [name, *lib["prefixes"]]:
                result.setdefault(_components(prefix)[0], set()).add(directory / lib["src_dir"])
    return result


def module_path(base: Path, module: Module) -> Path:
    return base.joinpath(*module[:-1], module[-1] + ".lean")


def project_info(root: Path) -> tuple[dict[Module, Path], set[str], dict[str, Path]]:
    """(modules discovered, project root names, root-name -> source base dir)."""
    libs = project_libs(root)
    bases: dict[str, Path] = {}
    for lib in libs.values():
        for prefix in lib["prefixes"]:
            bases[_components(prefix)[0]] = (root / lib["src_dir"]).resolve()
    modules: dict[Module, Path] = {}
    for path in library_files(root):
        for base in set(bases.values()):
            if base in path.parents:
                modules[tuple(path.relative_to(base).with_suffix("").parts)] = path
                break
    return modules, set(bases), bases


# --------------------------------------------------------------------------- lean --deps

DepsRunner = Callable[[dict[Module, Path], Path], "tuple[list[str], dict[Module, list[str] | str]]"]


class LeanDepsRunner:
    """Runs `lean --deps` per project file with a stub directory (empty `.olean` per project
    module) on the search path, so unbuilt project modules still resolve.  Call `close()` when
    done; `__call__` returns `(search dirs, {module: [olean paths printed by lean] | "error"})`."""

    def __init__(self, env: dict[str, str], search: list[str], lean_bin: str = "lean",
                 jobs: int = 8) -> None:
        self.env, self.search, self.lean_bin, self.jobs = env, search, lean_bin, jobs
        self._tmp = tempfile.TemporaryDirectory(prefix="deps-stub-")

    def close(self) -> None:
        self._tmp.cleanup()

    def __call__(self, files: dict[Module, Path], root: Path):
        stub = Path(self._tmp.name)
        for mod in files:
            target = stub.joinpath(*mod[:-1], mod[-1] + ".olean")
            target.parent.mkdir(parents=True, exist_ok=True)
            target.touch()
        lib = subprocess.run([self.lean_bin, "--print-libdir"], env=self.env, capture_output=True, text=True)
        libdir = [lib.stdout.strip()] if lib.returncode == 0 and lib.stdout.strip() else []
        dirs = [*self.search, *libdir, str(stub)]
        child_env = dict(self.env, LEAN_PATH=os.pathsep.join(dirs))

        def one(item: tuple[Module, Path]) -> tuple[Module, "list[str] | str"]:
            mod, path = item
            try:
                res = subprocess.run([self.lean_bin, "--deps", str(path)], cwd=root, env=child_env,
                                     capture_output=True, text=True, timeout=300)
            except (OSError, subprocess.TimeoutExpired) as exc:
                return mod, f"lean --deps could not run: {exc}"
            if res.returncode != 0 or res.stderr.strip():
                text = (res.stderr or res.stdout).strip()
                return mod, text.splitlines()[0][:200] if text else f"exit {res.returncode}"
            return mod, [os.path.normpath(x.strip()) for x in res.stdout.splitlines() if x.strip()]

        with ThreadPoolExecutor(max_workers=self.jobs) as pool:
            return dirs, dict(pool.map(one, files.items()))


def _unescape(text: str) -> str:
    """Inverse of `oneLine` in deps_exact.lean.txt (backslash and newline escaped)."""
    return re.sub(r"\\(\\|n)", lambda m: "\n" if m.group(1) == "n" else "\\", text)


class LeanBatchDepsRunner(LeanDepsRunner):
    """Same contract and same stub/search-path setup as `LeanDepsRunner`, but the per-file
    `lean --deps FILE` subprocesses are replaced by `lean --run deps_exact.lean.txt F1 ... Fk` over
    chunks of files: that trusted script runs the code path of `lean --deps` (`Lean/Shell.lean`:
    `Elab.parseImports`, then `findOLean` per import, search path from `getBuildDir`) for each file.
    Fail closed: a chunk with a non-zero exit, any stderr, or a file without its `DONE` line makes
    every affected file an error."""

    SCRIPT = HERE / "deps_exact.lean.txt"
    stubs: set[Module] = set()
    CHUNK = 600

    def __call__(self, files: dict[Module, Path], root: Path):
        stub = Path(self._tmp.name)
        for mod in self.stubs | files.keys():
            target = stub.joinpath(*mod[:-1], mod[-1] + ".olean")
            target.parent.mkdir(parents=True, exist_ok=True)
            target.touch()
        lib = subprocess.run([self.lean_bin, "--print-libdir"], env=self.env, capture_output=True, text=True)
        libdir = [lib.stdout.strip()] if lib.returncode == 0 and lib.stdout.strip() else []
        dirs = [*self.search, *libdir, str(stub)]
        child_env = dict(self.env, LEAN_PATH=os.pathsep.join(dirs))
        items = list(files.items())
        chunks = [items[k:k + self.CHUNK] for k in range(0, len(items), self.CHUNK)]

        def one(chunk: list[tuple[Module, Path]]) -> dict[Module, "list[str] | str"]:
            try:
                names = [str(p) for _, p in chunk]
                if any("\0" in n for n in names):  # impossible for a real path; fail closed
                    return {mod: "deps_exact: NUL in file name" for mod, _ in chunk}
                res = subprocess.run([self.lean_bin, "--run", str(self.SCRIPT)], input="".join(n + "\0" for n in names),
                                     cwd=root, env=child_env, capture_output=True, text=True, timeout=1800)
            except (OSError, subprocess.TimeoutExpired) as exc:
                return {mod: f"deps_exact could not run: {exc}" for mod, _ in chunk}
            if res.returncode != 0 or res.stderr.strip():
                text = (res.stderr or res.stdout).strip()
                why = text.splitlines()[0][:200] if text else f"exit {res.returncode}"
                return {mod: f"deps_exact chunk failed: {why}" for mod, _ in chunk}
            deps: dict[int, list[str]] = {k: [] for k in range(len(chunk))}
            err: dict[int, str] = {}
            done: set[int] = set()
            total = None
            for line in res.stdout.splitlines():
                tag, _, rest = line.partition(" ")
                if tag == "DEP":
                    k, _, path = rest.partition(" ")
                    deps[int(k)].append(os.path.normpath(_unescape(path).strip()))
                elif tag == "ERR":
                    k, _, msg = rest.partition(" ")
                    err[int(k)] = msg[:200]
                elif tag == "DONE":
                    done.add(int(rest))
                elif tag == "ALLDONE":
                    total = int(rest)
                else:
                    return {mod: f"deps_exact: unexpected output line {line[:100]!r}" for mod, _ in chunk}
            out: dict[Module, "list[str] | str"] = {}
            for k, (mod, _) in enumerate(chunk):
                if total != len(chunk) or k not in done:
                    out[mod] = "deps_exact: file not processed"
                elif k in err:
                    out[mod] = err[k]
                else:
                    out[mod] = [p for p in deps[k] if p]
            return out

        results: dict[Module, "list[str] | str"] = {}
        with ThreadPoolExecutor(max_workers=max(1, min(self.jobs, len(chunks)))) as pool:
            for part in pool.map(one, chunks):
                results.update(part)
        return dirs, results


def cross_validate(root: Path, files: dict[Module, Path], parsed: dict[Module, list[Module]],
                   runner: DepsRunner) -> list[str]:
    """Any disagreement between the header parser and `lean --deps` is an error."""
    dirs, results = runner(files, root)
    errors: list[str] = []

    def resolve(mod: Module) -> str | None:
        for d in dirs:
            cand = Path(d).joinpath(*mod[:-1], mod[-1] + ".olean")
            if cand.is_file():
                return os.path.normpath(str(cand))
        return None

    norm_dirs = sorted({os.path.normpath(str(d)) for d in dirs}, key=len, reverse=True)

    def to_module(olean: str) -> str:
        """Module name of an .olean path, relative to the search dir containing it.
        Comparing module names (not paths) makes the check independent of whether an
        import resolved to the stub or to a real built .olean (the same module)."""
        p_ = os.path.normpath(olean)
        for d in norm_dirs:
            if p_.startswith(d + os.sep):
                return ".".join(Path(p_[len(d) + 1:]).with_suffix("").parts)
        return "UNRESOLVED:" + p_

    for mod, path in sorted(files.items()):
        rel = path.relative_to(root) if root in path.parents else path
        got = results.get(mod)
        if got is None or isinstance(got, str):
            errors.append(f"{rel}:0:deps-failed:{got or 'no result'}")
            continue
        lean_set = {x for x in got if not x.endswith(os.sep + "Init.olean")}
        parser_set: set[str] = set()
        for imp in parsed.get(mod, []):
            r = resolve(imp)
            if r is None:
                errors.append(f"{rel}:0:deps-disagreement:parser import {'.'.join(imp)} not resolvable")
            elif not r.endswith(os.sep + "Init.olean"):
                parser_set.add(r)
        parser_set = {to_module(x) for x in parser_set}
        lean_set = {to_module(x) for x in lean_set}
        if parser_set != lean_set:
            errors.append(f"{rel}:0:deps-disagreement:parser-only={sorted(parser_set - lean_set)} "
                          f"lean-only={sorted(lean_set - parser_set)}")
    return errors


def _parse_file(path: Path, *, header_only: bool = False) -> tuple:
    """`parse_import_modules` of one file, with its two failure modes as values (worker-safe)."""
    try:
        text = path.read_bytes().decode("utf-8")
        imports = parse_import_modules(text, header_only=True) if header_only else parse_import_modules(text)
        return ("ok", imports)
    except UnicodeDecodeError:
        return ("not-utf8",)
    except Unlintable as exc:
        return ("unlintable", exc.reason)


def _parse_all(paths: list[Path]) -> dict[Path, tuple]:
    """Header-parse files in GUARD_JOBS worker processes (pure per file; same values as serial)."""
    try:
        jobs = max(1, int(os.environ.get("GUARD_JOBS", "8")))
    except ValueError:
        jobs = 8
    if jobs == 1 or len(paths) < 64:
        return {}
    import multiprocessing
    from concurrent.futures import ProcessPoolExecutor
    with ProcessPoolExecutor(min(jobs, 32), mp_context=multiprocessing.get_context("fork")) as pool:
        return dict(zip(paths, pool.map(_parse_file, paths, chunksize=32)))


def check(root: Path, manifest_path: Path, deps_runner: DepsRunner | None | str = "lean",
          changed: str | None = None) -> list[str]:
    """Check selected headers and, when drafts exist, their quarantine graph."""
    root = root.resolve()
    errors: list[str] = []
    external = external_libraries(root)
    modules, proj_roots, bases = project_info(root)
    allowed = external.keys() | CORE_ROOTS | proj_roots
    selected = changed_files(root, changed) if changed is not None else set(modules.values())
    try:
        data = json.loads(manifest_path.read_text(encoding="utf-8"))
    except (OSError, ValueError) as exc:
        return [f"{manifest_path}:0:manifest-unreadable ({exc})"]
    anchors = data.get("anchors") if isinstance(data, dict) else None
    if not isinstance(anchors, list):
        return [f"{manifest_path}:0:manifest-malformed (anchors must be an array)"]
    has_drafts = any(isinstance(a, dict) and a.get("state") == "DRAFT_SORRY" for a in anchors)
    graph: dict[Module, set[Module]] = {}
    todo = [mod for mod, path in modules.items() if has_drafts or path in selected]
    paths = dict(modules)
    parsed: dict[Module, list[Module]] = {}
    seen: set[Module] = set()
    preparsed = _parse_all([paths[m] for m in todo if paths[m] in selected])
    while todo:
        mod = todo.pop()
        if mod in seen:
            continue
        seen.add(mod)
        path = paths[mod]
        rel = path.relative_to(root) if root in path.parents else path
        graph[mod] = set()
        in_scope = changed is None or path in selected
        result = preparsed.get(path) or _parse_file(path, header_only=not in_scope)
        if result[0] == "not-utf8":
            errors.append(f"{rel}:0:not-utf8")
            continue
        if result[0] == "unlintable":
            errors.append(f"{rel}:0:unlintable:{result[1]}")
            continue
        imports = result[1]
        parsed[mod] = [imp for _, imp in imports]
        for line, imp in imports:
            if not in_scope:
                if imp in modules:
                    graph[mod].add(imp)
                continue
            top, shown = imp[0], ".".join(imp)
            if top in META_ROOTS:
                errors.append(f"{rel}:{line}:forbidden-meta-import:{shown}")
                continue
            if top in FORBIDDEN_ROOTS or top not in allowed or (len(imp) == 1 and top in FORBIDDEN_UMBRELLAS):
                errors.append(f"{rel}:{line}:disallowed-import:{shown}")
                continue
            if top in proj_roots:
                target = module_path(bases[top], imp)
                if not target.is_file():
                    errors.append(f"{rel}:{line}:unresolved-project-import:{shown}")
                    continue
                graph[mod].add(imp)
                if imp not in paths:  # == setdefault, without resolving an already-known module again
                    paths[imp] = target.resolve()
                if has_drafts or changed is None:
                    todo.append(imp)
    checked = {mod: path for mod, path in paths.items() if changed is None or path in selected}
    if deps_runner is not None and checked:
        runner = deps_runner
        if runner == "lean":
            env = dict(os.environ, LEAN_PATH="", LEAN_SRC_PATH="")
            runner = LeanBatchDepsRunner(env, [], jobs=4)
            refs = {dep for mod in checked for dep in parsed.get(mod, [])}
            runner.stubs = {
                dep for dep in refs
                if dep in paths or any(module_path(base, dep).is_file() for base in external.get(dep[0], ()))
            }
        try:
            errors.extend(cross_validate(root, checked, parsed, runner))
        finally:
            close = getattr(runner, "close", None)
            if close:
                close()
    errors.extend(quarantine(root, manifest_path, graph, paths))
    errors.extend(comparator_import_errors(root, changed))
    return errors


_IMPORT_TOKEN = re.compile(r"(?<![\w'.])import(?![\w'])\s+(?:all\s+)?(" + _IDENT + r"(?:\." + _IDENT + r")*)")


def comparator_import_errors(root: Path, changed: str | None) -> list[str]:
    """No file may import a `Comparator.*.Challenge` module, in any form (plain, public, meta, all,
    guillemets, anywhere in the text), and no file outside `Comparator/` may import any `Comparator.*`."""
    from lint_forbidden import lint_files
    selected = changed_files(root, changed) if changed is not None else None
    files, _ = lint_files(root)
    errors: list[str] = []
    for path in files:
        if selected is not None and path not in selected:
            continue
        rel = path.relative_to(root)
        try:
            text = path.read_bytes().decode("utf-8")
            masked = mask(text, keep_guillemets=True)
        except (UnicodeDecodeError, Unlintable):
            continue  # reported by the other checks of this layer
        for match in _IMPORT_TOKEN.finditer(masked):
            module = _components(match.group(1))
            if module[:1] != ["Comparator"]:
                continue
            line = masked.count("\n", 0, match.start()) + 1
            if module[-1] == "Challenge":
                errors.append(f"{rel}:{line}:imports-comparator-challenge:{'.'.join(module)}")
            if rel.parts[:1] != ("Comparator",):
                errors.append(f"{rel}:{line}:imports-comparator-outside:{'.'.join(module)}")
    return errors


def quarantine(root: Path, manifest_path: Path, graph: dict[Module, set[Module]],
               paths: dict[Module, Path]) -> list[str]:
    try:
        data = json.loads(manifest_path.read_text(encoding="utf-8"))
    except (OSError, json.JSONDecodeError) as exc:
        return [f"{manifest_path}:0:manifest-unreadable ({exc})"]
    anchors = data.get("anchors") if isinstance(data, dict) else None
    if not isinstance(anchors, list):
        return [f"{manifest_path}:0:manifest-malformed (anchors must be an array)"]
    errors: list[str] = []
    # `target in closure(mod)` (closure reflexive) iff `mod in importers(target)`, where importers is
    # the reflexive closure over reversed edges: one BFS per anchor module instead of one per module.
    reverse: dict[Module, set[Module]] = {}
    for src, targets in graph.items():
        for tgt in targets:
            reverse.setdefault(tgt, set()).add(src)
    importers_cache: dict[Module, set[Module]] = {}

    def importers(target: Module) -> set[Module]:
        if target not in importers_cache:
            seen, todo = set(), [target]
            while todo:
                cur = todo.pop()
                if cur not in seen:
                    seen.add(cur)
                    todo.extend(reverse.get(cur, ()))
            importers_cache[target] = seen
        return importers_cache[target]
    for number, anchor in enumerate(anchors):
        tag = f"{manifest_path.name}:anchor[{number}]"
        if not isinstance(anchor, dict):
            errors.append(f"{tag}:malformed")
            continue
        if anchor.get("kind") != "theorem" or anchor.get("state") != "DRAFT_SORRY":
            continue
        impl = anchor.get("implementation")
        allow = anchor.get("draft_allowlist")
        rel = anchor.get("path")
        if (not isinstance(rel, str) or not isinstance(impl, dict)
                or not isinstance(impl.get("module"), str) or not isinstance(allow, dict)):
            errors.append(f"{tag}:malformed-draft-anchor")
            continue
        frozen = (root / rel).resolve()
        frozen_mod = tuple(Path(rel).with_suffix("").parts)
        provider_mod = tuple(impl["module"].split("."))
        provider_file = module_path(root, provider_mod).resolve()
        approved = {frozen}
        for values in allow.values():
            if isinstance(values, list):
                approved.update((root / v).resolve() for v in values if isinstance(v, str))
        provider_approved = {frozen, provider_file}
        frozen_importers, provider_importers = importers(frozen_mod), importers(provider_mod)
        for mod in sorted(graph):
            path = paths[mod].resolve()
            shown = path.relative_to(root) if root in path.parents else path
            if path not in approved and mod in frozen_importers:
                errors.append(f"{shown}:0:imports-draft-anchor:{'.'.join(frozen_mod)}")
            if path not in provider_approved and mod in provider_importers:
                errors.append(f"{shown}:0:imports-draft-provider:{'.'.join(provider_mod)}")
    return errors


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--root", required=True, type=Path)
    parser.add_argument("--manifest", type=Path, default=Path("frozen-anchors.json"))
    parser.add_argument("--changed", metavar="BASE", help="check only added or modified library headers")
    args = parser.parse_args(argv)
    manifest = args.manifest if args.manifest.is_absolute() else args.root / args.manifest
    try:
        errors = check(args.root, manifest, **({"changed": args.changed} if args.changed else {}))
    except (EnvironmentError_, OSError, ValueError, KeyError, Unlintable) as exc:
        print(f"GUARD_FAIL check_imports\n{exc}")
        return 1
    if errors:
        print("GUARD_FAIL check_imports")
        for e in errors:
            print(e)
        return 1
    print("GUARD_OK check_imports")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
