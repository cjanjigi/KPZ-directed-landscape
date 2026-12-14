#!/usr/bin/env python3
"""Check transitive axioms of changed or all project constants, including private ones.

Run after LAKE_RESTORE_ARTIFACTS=true lake build. Draft exceptions are bound to
the manifest path and export. Other modules may never depend on sorryAx.
"""
from __future__ import annotations

import argparse
import json
import subprocess
import sys
from pathlib import Path

from check_imports import project_info
from kernel_replay import changed_modules, lib_dir, lib_modules, require_artifacts
from lint_forbidden import manifest_authorization

HERE = Path(__file__).resolve().parent


def drafts_for(root: Path, manifest: Path, selected: set[str]) -> dict[str, str]:
    data = json.loads(manifest.read_text(encoding="utf-8"))
    _, errors = manifest_authorization(root, data)
    if errors:
        raise ValueError("\n".join(errors))
    modules, _, _ = project_info(root)
    specs = {path: "/".join(mod) for mod, path in modules.items()}
    drafts = {}
    for anchor in data["anchors"]:
        if anchor["state"] == "DRAFT_SORRY" and anchor["kind"] == "theorem":
            spec = specs.get(root / anchor["path"])
            if spec is None:
                raise ValueError(f"draft outside project libraries: {anchor['path']}")
            if spec in selected:
                drafts[spec] = anchor["export"]
    return drafts


def sweep(root: Path, manifest: Path, mods: list[str]) -> int:
    drafts = drafts_for(root, manifest, set(mods))
    require_artifacts(root, mods)
    if not mods:
        print("GUARD_OK axiom_sweep (0 constants)")
        return 0
    command = ["lake", "env", "lean", "--run", str(HERE / "axiom_sweep.lean.txt"),
               str(lib_dir(root))]
    # NUL-delimited input is unambiguous and avoids the command-line size limit.
    payload = "".join(f"{mod}\0{drafts.get(mod, '')}\0" for mod in mods)
    child = subprocess.run(command, cwd=root, input=payload, text=True, capture_output=True)
    print(child.stdout, end="")
    print(child.stderr, end="", file=sys.stderr)
    lines = child.stdout.splitlines()
    if (child.returncode or child.stderr or not lines or not lines[-1].startswith("SWEPT ")
            or any(line.startswith(("BAD ", "AXIOMDECL ")) for line in lines)):
        print("axiom_sweep: FAILED", file=sys.stderr)
        return 1
    count = int(lines[-1].split()[1])
    print(f"GUARD_OK axiom_sweep ({count} constants)")
    return 0


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--root", type=Path, default=Path.cwd())
    parser.add_argument("--manifest", type=Path, default=Path("frozen-anchors.json"))
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--changed", metavar="BASE")
    mode.add_argument("--full", action="store_true", help="sweep all project modules (default)")
    args = parser.parse_args()
    root = args.root.resolve()
    try:
        mods = changed_modules(root, args.changed) if args.changed else lib_modules(root)
        return sweep(root, root / args.manifest, mods)
    except (ValueError, OSError) as exc:
        print(f"axiom_sweep: FAILED: {exc}", file=sys.stderr)
        return 1


if __name__ == "__main__":
    raise SystemExit(main())
