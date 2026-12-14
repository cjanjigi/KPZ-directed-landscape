#!/usr/bin/env python3
"""Run archived rejection fixtures in disposable core-only Lean packages."""
from __future__ import annotations

import argparse
import hashlib
import json
import os
import shutil
import subprocess
import sys
import tempfile
import time
from pathlib import Path

HERE = Path(__file__).resolve().parent
TOOLCHAIN = "leanprover/lean4:v4.35.0-rc2"
EMPTY = {"schema_version": 1, "manifest_state": "AUTHOR_APPROVED",
         "seal_limits": {"max_body_lines": 3, "max_body_bytes": 240}, "anchors": []}


def run(root: Path, *argv: str, expected: str | None = None) -> str:
    proc = subprocess.run(argv, cwd=root, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    if expected is None and proc.returncode == 0:
        return proc.stdout
    if expected and expected in proc.stdout and proc.returncode != 0:
        return proc.stdout
    raise RuntimeError(f"{argv[0]} returned {proc.returncode}\n{proc.stdout}")


def write(root: Path, file: str, text: str) -> None:
    path = root / file
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(text, encoding="utf-8")


def draft(root: Path, name: str, proposition: str = "True") -> None:
    provider = "Provider"
    rel = f"{name}/Frozen/Draft.lean"
    prefix = (f"module\n-- FROZEN_ANCHOR_PREFIX_BEGIN\npublic import {name}.{provider}\n"
              f"public theorem {name}.draft : {proposition} :=\n-- FROZEN_ANCHOR_PROOF_BEGIN\n")
    suffix = "-- FROZEN_ANCHOR_PROOF_END\n-- FROZEN_ANCHOR_SUFFIX_BEGIN\n-- FROZEN_ANCHOR_SUFFIX_END\n"
    write(root, rel, prefix + "  by sorry\n" + suffix)
    write(root, f"{name}/{provider}.lean", "module\n")
    digest = lambda value: hashlib.sha256(value.encode()).hexdigest()
    entry = {
        "id": "draft", "kind": "theorem", "path": rel, "export": f"{name}.draft",
        "state": "DRAFT_SORRY", "abi_sha256": digest(proposition), "definition_closure": [],
        "author_approval": {"approved_by": "fixture", "approved_at": "fixture",
                            "approval_ref": "fixture", "approval_version": "1"},
        "source": {"revision": "fixture", "range": "fixture"},
        "contract": {"id": "fixture", "version": "1"},
        "split_policy": {"source_group": "draft", "mode": "NOT_SPLIT", "ruling_ref": "fixture"},
        "implementation": {"module": f"{name}.{provider}", "export": f"{name}.impl"},
        "prefix_sha256": digest(prefix), "suffix_sha256": digest(suffix),
        "draft_allowlist": {"frozen_paths": [rel], "audit_paths": []},
    }
    write(root, "frozen-anchors.json", json.dumps(dict(EMPTY, anchors=[entry])))


COMPARATOR_STANZA = "\nlean_lib «Comparator» where\n  globs := #[.submodules `Comparator]\n"
COMPARATOR_EXTRA_LIB = "\nlean_lib «ExtraCmp» where\n  roots := #[`Comparator.WhiteNoise.Challenge]\n"
COMPARATOR_VARIANTS = {
    "": "", "1": COMPARATOR_STANZA, "extra_lib": COMPARATOR_STANZA + COMPARATOR_EXTRA_LIB,
    "srcdir": COMPARATOR_STANZA + '  srcDir := "Proj"\n',
    "default_target": "\n@[default_target]" + COMPARATOR_STANZA,
}
REAL_COMPARATOR = HERE.parents[1] / "Comparator"


def comparator_tree(root: Path) -> None:
    """The two real Challenges (their `public import Mathlib.*` lines dropped: the toy has no Mathlib)
    and real comparator.json files, with toy SolutionBasic/Solution declaring the same theorem names."""
    sys.path.insert(0, str(HERE))
    from common import COMPARATOR_KEYS
    for key in COMPARATOR_KEYS:
        real = REAL_COMPARATOR / key
        text = "".join(line for line in (real / "Challenge.lean").read_text().splitlines(True)
                       if not line.startswith("public import Mathlib."))
        write(root, f"Comparator/{key}/Challenge.lean", text)
        config = (real / "comparator.json").read_text()
        write(root, f"Comparator/{key}/comparator.json", config)
        names = json.loads(config)["theorem_names"]
        write(root, f"Comparator/{key}/SolutionBasic.lean", "module\n")
        write(root, f"Comparator/{key}/Solution.lean", f"module\npublic import Comparator.{key}.SolutionBasic\n"
              "public section\n" + "".join(f"theorem {n} : True := trivial\n" for n in names))


def package(root: Path, name: str, *, with_draft: bool, comparator: str = "") -> None:
    extra = COMPARATOR_VARIANTS[comparator]
    write(root, "lakefile.lean", f"""import Lake
open Lake DSL
package toy where
  enableArtifactCache := true
  leanOptions := #[]
@[default_target]
lean_lib {name} where
  globs := #[.andSubmodules `{name}]
""" + extra)
    write(root, "lean-toolchain", TOOLCHAIN + "\n")
    write(root, "lake-manifest.json", '{"version":"1.2.0","packagesDir":".lake/packages",'
          '"packages":[],"name":"toy","lakeDir":".lake"}\n')
    write(root, "frozen-anchors.json", json.dumps(EMPTY))
    write(root, f"{name}.lean", f"module\npublic import {name}.Good\n")
    write(root, f"{name}/Good.lean", "module\npublic theorem good : True := True.intro\n")
    if with_draft:
        draft(root, name)


def fixture_revision(root: Path) -> str:
    run(root, "git", "init", "-q")
    run(root, "git", "add", ".")
    tree = run(root, "git", "write-tree").strip()
    commit = run(root, "git", "-c", "user.name=Fixture", "-c", "user.email=fixture@example.invalid",
                 "commit-tree", tree, "-m", "Guard fixture").strip()
    run(root, "git", "update-ref", "HEAD", commit)
    return commit


def overlay(root: Path, fixture: Path) -> None:
    for path in (fixture / "overlay").rglob("*"):
        if path.is_file():
            relative = str(path.relative_to(fixture / "overlay"))
            for suffix in (".lean.txt", ".json.txt"):  # fixtures never carry a file named comparator.json
                if relative.endswith(suffix):
                    relative = relative.removesuffix(".txt")
            write(root, relative, path.read_text())
    if (fixture / "apply.sh").is_file():
        run(root, "bash", str(fixture / "apply.sh"))


def static(root: Path, fixture: Path, expect: str, direct: bool, cfg: dict[str, str] | None = None) -> None:
    cfg = cfg or {}
    package(root, "Proj", with_draft=True, comparator=cfg.get("COMPARATOR", ""))
    for p in HERE.iterdir():
        if p.is_file() and p.suffix in {".py", ".sh", ".txt"}:
            write(root, "scripts/guards/" + p.name, p.read_text())
    if cfg.get("BASE") == "comparator":
        comparator_tree(root)
    base = fixture_revision(root)
    overlay(root, fixture)
    if cfg.get("FULL") == "1":  # the same verdict from the whole-tree layers (no --changed)
        layer = "lint_forbidden" if expect == "check_lean_modules" else expect
        if expect == "pass":
            output = run(root, "bash", str(HERE / "static_checks.sh"), str(root))
            if "STATIC_PASSED" not in output:
                raise RuntimeError(output)
        else:
            run(root, "bash", str(HERE / "static_checks.sh"), str(root), expected=f"STATIC_FAILED: {layer}")
    if direct:
        output = run(root, sys.executable, str(HERE / "lint_forbidden.py"),
                     "--root", str(root), "--manifest", "frozen-anchors.json",
                     "--changed", base, "--allowed-root", "Proj", expected="GUARD_FAIL lint_forbidden")
        if "lakefile.lean:" not in output:
            raise RuntimeError(output)
    elif expect == "pass":
        output = run(root, "bash", str(HERE / "land_static.sh"), "--base", base)
        if "STATIC_PASSED" not in output:
            raise RuntimeError(output)
    else:
        layer = "lint_forbidden" if expect == "check_lean_modules" else expect
        output = run(root, "bash", str(HERE / "land_static.sh"), "--base", base,
                     expected=f"STATIC_FAILED: {layer}")
        if expect == "check_lean_modules" and "check_lean_modules: FAIL" not in output:
            raise RuntimeError(output)


def compiled(root: Path, fixture: Path, expect: str) -> None:
    package(root, "Fx", with_draft=False)
    overlay(root, fixture)
    if (root / "Fx/Bad.lean").exists() and expect != "kernel_replay":
        path = root / "Fx/Bad.lean"
        text = path.read_text()
        if "theorem Fx.draft : 1 = 2 := by sorry" in text:
            draft(root, "Fx", "1 = 2")
            tail = text.split("\n", 1)[1]
            if tail.strip():
                write(root, "Fx/Bad.lean", "module\nimport Fx.Frozen.Draft\n" + tail)
            else:
                path.unlink()
        else:
            write(root, "frozen-anchors.json", json.dumps(EMPTY))
    if expect == "exact":
        base = fixture_revision(root)
        path = root / "Fx.lean"
        path.write_text(path.read_text() + "-- changed root only\n")
    if expect == "build":
        run(root, "nice", "-n", "5", "lake", "build", "Fx", expected="Fx/Bad.lean")
        return
    run(root, "nice", "-n", "5", "lake", "build", "Fx")
    if expect == "exact":
        command = (sys.executable, str(HERE / "kernel_replay.py"))
        output = run(root, *command, "--changed", base)
        if "GUARD_OK kernel_replay (1 modules)" not in output:
            raise RuntimeError(output)
        run(root, *command, "--full", expected="REPLAY FAILED")
    elif expect == "axiom_sweep":
        output = run(root, sys.executable, str(HERE / "axiom_sweep.py"), "--full", expected="BAD ")
        if "SWEPT " not in output:
            raise RuntimeError(output)
    else:
        run(root, sys.executable, str(HERE / "axiom_sweep.py"), "--full")
        run(root, sys.executable, str(HERE / "kernel_replay.py"), "--full",
            expected="REPLAY FAILED" if expect == "kernel_replay" else None)


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cases", nargs="*", help="fixture names (default: all)")
    args = parser.parse_args()
    cases = HERE / "mutations"
    names = args.cases or sorted(p.name for p in cases.iterdir())
    start = time.monotonic()
    failed = 0
    with tempfile.TemporaryDirectory(prefix="guard-mutations-", dir=os.getenv("GUARD_RUN_DIR")) as temp:
        cache = Path(temp) / "cache"
        os.environ.update(LAKE_CACHE_DIR=str(cache), LAKE_ARTIFACT_CACHE="true",
                          LAKE_RESTORE_ARTIFACTS="true", PYTHONDONTWRITEBYTECODE="1")
        for name in names:
            if name not in {p.name for p in cases.iterdir()}:
                parser.error(f"unknown fixture {name}")
            fixture = cases / name
            cfg = dict(line.split("=", 1) for line in (fixture / "meta").read_text().splitlines())
            with tempfile.TemporaryDirectory(prefix=name + "-", dir=temp) as trial:
                root = Path(trial)
                try:
                    if cfg["KIND"] == "fixture":
                        compiled(root, fixture, cfg["EXPECT"])
                    else:
                        static(root, fixture, cfg["EXPECT"], cfg.get("DIRECT") == "1", cfg)
                    print(f"ok {name}", flush=True)
                except RuntimeError as exc:
                    print(f"FAIL {name}: {exc}", file=sys.stderr, flush=True)
                    failed += 1
    print(f"MUTATIONS {'FAILED' if failed else 'PASSED'} {len(names) - failed}/{len(names)} "
          f"({time.monotonic() - start:.2f}s)")
    return int(bool(failed))


if __name__ == "__main__":
    raise SystemExit(main())
