#!/usr/bin/env python3
"""Replay restored project modules with the Lean kernel.

Use --changed BASE for added or modified library modules or --full for all
sourced project artifacts. Full mode rejects sources without artifacts and
warns about orphaned artifacts. Object paths such as Fx/P.Q are exact module
components, so Fx.«P.Q» stays distinct from Fx.P.Q.

The Comparator library (Challenges, SolutionBasic, Solutions) is never replayed here: exactly the fixed
modules of common.COMPARATOR_MODULE_SPECS are excluded, and any other
Comparator source fails closed.

Run after LAKE_RESTORE_ARTIFACTS=true lake build.
Success marker: GUARD_OK kernel_replay (<n> modules).
"""
from __future__ import annotations
import argparse, os, subprocess, sys
from pathlib import Path

from check_imports import project_info
from common import changed_files, comparator_exclusions
from lint_forbidden import lakefile_blocks

HERE = Path(__file__).resolve().parent


LIBDIR_REL = Path(".lake") / "build" / "lib" / "lean"
EXCLUDED_TOP = {".lake", ".git", "source"}


def lib_dir(root: Path) -> Path:
    d = root / LIBDIR_REL
    if not d.is_dir():
        sys.exit(f"kernel_replay: {d} does not exist: the project package is not built (fail closed)")
    return d


def built_modules(root: Path) -> list[str]:
    """Exactly what Lake built for the root package: every `*.olean` under `.lake/build/lib/lean`.
    A module is a `/`-separated tuple of name components taken verbatim from the path (a component
    may contain dots: `Fx/P.Q.olean` is `Fx.«P.Q»`, distinct from `Fx/P/Q.olean`). No lakefile parsing,
    no prefix semantics. `.olean.server`/`.olean.private` are parts, not modules."""
    d = lib_dir(root).resolve()
    mods = []
    for dirpath, _, files in os.walk(d, followlinks=True):
        for f in files:
            if f.endswith(".olean"):
                rel = (Path(dirpath) / f).relative_to(d)
                mods.append("/".join(rel.with_suffix("").parts[:-1] + (rel.name[: -len(".olean")],)))
    return sorted(mods)


def src_dirs(root: Path) -> list[str]:
    """Candidate `srcDir` prefixes (always including the root itself). Over-approximate on purpose:
    an unmatched source file fails closed, a spurious prefix only matters if a built module has the same name."""
    blocks = lakefile_blocks((root / "lakefile.lean").read_text(encoding="utf-8"))
    return sorted({"", *(str(Path(b["src_dir"])) for b in blocks if Path(b["src_dir"]) != Path("."))})


def project_sources(root: Path) -> list[Path]:
    out = []
    for dirpath, dirs, files in os.walk(root):
        rel = Path(dirpath).relative_to(root)
        if rel == Path("."):
            dirs[:] = [x for x in dirs if x not in EXCLUDED_TOP]
        out += [Path(dirpath, f).relative_to(root) for f in files if f.endswith(".lean")]
    return sorted(out)


def unbuilt_sources(root: Path, mods: set[str]) -> list[str]:
    bad = []
    prefixes = src_dirs(root)
    excluded = {spec + ".lean" for spec in comparator_exclusions(root)}  # fails closed on any other source
    for rel in project_sources(root):
        if rel == Path("lakefile.lean") or rel.as_posix() in excluded:
            continue
        parts = rel.with_suffix("").parts[:-1] + (rel.name[: -len(".lean")],)
        cands = set()
        for p in prefixes:
            pp = tuple(x for x in p.split("/") if x)
            if parts[: len(pp)] == pp and len(parts) > len(pp):
                cands.add("/".join(parts[len(pp):]))
        if not (cands & mods):
            bad.append(str(rel))
    return bad


def has_source(root: Path, mod: str, prefixes: list[str]) -> bool:
    """A `.lean` file for `mod` exists under the root or some `srcDir` prefix. Deliberately looks ANYWHERE
    in the tree (also `source/`, `archive-*`): only a module with no source file at all is an orphan."""
    rel = Path(*mod.split("/")).with_name(mod.split("/")[-1] + ".lean")
    return any((root / p / rel).is_file() for p in prefixes)


def orphan_modules(root: Path, mods: list[str]) -> list[str]:
    prefixes = src_dirs(root)
    return [m for m in mods if not has_source(root, m, prefixes)]


def lib_modules(root: Path) -> list[str]:
    """The modules to sweep and replay: built modules that have a source file. Every project source must
    have a built module (else FAIL, closed). Built outputs of DELETED sources (orphans left by incremental
    builds) are ignored with a one-line warning: importing them can clash with their successors' exports."""
    excluded = comparator_exclusions(root)
    built = [m for m in built_modules(root) if m not in excluded]
    stray = [m for m in built if m.split("/")[0] == "Comparator"]  # a built Comparator module with no fixed name
    if stray:
        sys.exit("kernel_replay: built module of the Comparator library outside the fixed list: " + ", ".join(stray))
    missing = unbuilt_sources(root, set(built))
    if missing:
        sys.exit("kernel_replay: unbuilt or unreplayed source (no built .olean for): " + ", ".join(missing))
    orphans = set(orphan_modules(root, built))
    if orphans:
        print(f"kernel_replay: WARNING ignoring {len(orphans)} orphaned .olean (no source file): "
              + ", ".join(sorted(orphans)), file=sys.stderr)
    return [m for m in built if m not in orphans]


def changed_modules(root: Path, base: str) -> list[str]:
    selected = changed_files(root, base)
    modules, _, _ = project_info(root)
    excluded = comparator_exclusions(root)
    return sorted(spec for mod, path in modules.items()
                  if path in selected and (spec := "/".join(mod)) not in excluded)


def require_artifacts(root: Path, mods: list[str]) -> None:
    if not mods:
        return
    build = lib_dir(root)
    for spec in mods:
        path = build / (spec + ".olean")
        if not path.is_file():
            sys.exit(f"missing {path}; run LAKE_RESTORE_ARTIFACTS=true lake build first")


def replay(root: Path, mods: list[str]) -> int:
    """Replay `mods` with the kernel, split round-robin into KERNEL_REPLAY_JOBS (default 4) concurrent
    workers. Each worker runs the unchanged replay_exact program on its chunk in batches of
    KERNEL_REPLAY_BATCH (default 25) modules, one fresh process per batch, so that a process does not keep the environments of a whole chunk.
    Some modules need far more memory than the others (UpdateD/MassTransfer exceeded 38 GB on 2026-12-01); batching does not help with those."""
    import os, threading
    print(f"kernel_replay: replaying {len(mods)} modules exactly", flush=True)
    if not mods:
        return 0
    require_artifacts(root, mods)
    jobs = max(1, min(int(os.environ.get("KERNEL_REPLAY_JOBS", "4")), len(mods)))
    chunks = [mods[i::jobs] for i in range(jobs)]
    lib = str(lib_dir(root).resolve())
    done: list[str] = []
    lock = threading.Lock()
    rcs: list[int] = [1] * jobs

    batch = max(1, int(os.environ.get("KERNEL_REPLAY_BATCH", "25")))

    def run(k: int, chunk: list[str]) -> None:
        for i in range(0, len(chunk), batch):
            cmd = ["lake", "env", "lean", "--run", str(HERE / "replay_exact.lean.txt"), lib, *chunk[i:i + batch]]
            proc = subprocess.Popen(cmd, cwd=root, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)
            def pump_err() -> None:
                for line in proc.stderr:
                    with lock:
                        sys.stderr.write(f"[chunk {k}] {line}")
            te = threading.Thread(target=pump_err); te.start()
            for line in proc.stdout:
                with lock:
                    if line.startswith("replayed "):
                        done.append(line[len("replayed "):].strip())
                        print(f"[chunk {k}] {line.rstrip()}  ({len(done)}/{len(mods)})", flush=True)
                    else:
                        sys.stdout.write(f"[chunk {k}] {line}")
            rcs[k] = proc.wait(); te.join()
            if rcs[k]:
                return  # fail closed: no later batch runs after a failure
        rcs[k] = 0

    threads = [threading.Thread(target=run, args=(k, c)) for k, c in enumerate(chunks)]
    for th in threads: th.start()
    for th in threads: th.join()
    if any(rcs) or sorted(done) != sorted(mods):
        print(f"kernel_replay: FAILED (rcs={rcs}, {len(done)}/{len(mods)} replayed)", file=sys.stderr)
        return 1
    return 0


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--root", type=Path, default=Path.cwd())
    g = ap.add_mutually_exclusive_group(required=True)
    g.add_argument("--full", action="store_true")
    g.add_argument("--changed", metavar="BASE_REF")

    a = ap.parse_args()
    root = a.root.resolve()
    if a.full:
        mods = lib_modules(root)
        if not mods and project_sources(root) not in ([], [Path("lakefile.lean")]):
            print("kernel_replay: 0 built modules but project sources exist (fail closed)", file=sys.stderr)
            return 1
    else:
        mods = changed_modules(root, a.changed)
        print(f"kernel_replay: {len(mods)} changed modules vs {a.changed}")
    if replay(root, mods) != 0:
        return 1
    print(f"GUARD_OK kernel_replay ({len(mods)} modules)")
    return 0


if __name__ == "__main__":
    sys.exit(main())
