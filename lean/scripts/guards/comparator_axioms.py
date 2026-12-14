#!/usr/bin/env python3
"""Check `#print axioms` of one built Comparator Solution, in its own process.

`--key K` (K in common.COMPARATOR_KEYS) reads Comparator/K/comparator.json (duplicate keys are
refused), imports the already built module `Comparator.K.Solution` and prints the axioms of every
name in `theorem_names`.  Each theorem must depend on exactly propext, Classical.choice and
Quot.sound.  A missing build, an unknown theorem, a different axiom set or any other output fails.

The nightly runs this script once per key to check each Solution in isolation.
Run after `lake build Comparator.K.Solution`.
Success marker: GUARD_OK comparator_axioms K.
"""
from __future__ import annotations

import argparse
import re
import subprocess
import sys
import tempfile
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from common import COMPARATOR_AXIOMS, COMPARATOR_KEYS, COMPARATOR_THEOREMS, load_json_strict  # noqa: E402

NAME = re.compile(r"[A-Za-z_][A-Za-z0-9_]*(?:\.[A-Za-z_][A-Za-z0-9_]*)*")
AXIOMS = re.compile(r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)")


def check(root: Path, key: str) -> list[str]:
    if key not in COMPARATOR_KEYS:
        return [f"unknown Comparator key {key!r}"]
    try:
        data = load_json_strict((root / "Comparator" / key / "comparator.json").read_text(encoding="utf-8"))
    except (OSError, ValueError) as exc:
        return [f"comparator.json unreadable: {exc}"]
    module = f"Comparator.{key}.Solution"
    names = data.get("theorem_names") if isinstance(data, dict) else None
    if (not isinstance(data, dict) or data.get("solution_module") != module or not isinstance(names, list)
            or not names or not all(isinstance(n, str) and NAME.fullmatch(n) for n in names)):
        return [f"comparator.json of {key}: solution_module must be {module} and theorem_names a list of names"]
    if names != list(COMPARATOR_THEOREMS[key]):
        return [f"comparator.json of {key}: theorem_names {names} must be exactly {list(COMPARATOR_THEOREMS[key])}"]
    with tempfile.TemporaryDirectory(prefix="comparator-axioms-") as temp:
        source = Path(temp) / "Axioms.lean"
        source.write_text(f"import {module}\n" + "".join(f"#print axioms {n}\n" for n in names), encoding="utf-8")
        child = subprocess.run(["lake", "env", "lean", str(source)], cwd=root, text=True, capture_output=True)
    if child.returncode or child.stderr.strip():
        return [f"lean failed on {module} (is it built?): {(child.stdout + child.stderr).strip()[:600]}"]
    # one `#print axioms` message per name, in order, and nothing else (a warning is a failure)
    text = child.stdout.strip()
    found = AXIOMS.findall(text)
    if len(found) != len(names) or len(AXIOMS.sub("", text).strip()) != 0:
        return [f"unexpected output for {module}: {text[:600]}"]
    errors = []
    for name, (shown, listed) in zip(names, found):
        got = [a.strip() for a in (listed or "").split(",") if a.strip()]
        if shown != name:
            errors.append(f"{name}: Lean printed the axioms of {shown!r} instead (the name resolves elsewhere)")
        elif len(got) != len(set(got)) or set(got) != COMPARATOR_AXIOMS:
            errors.append(f"{name}: axioms {got}, expected exactly {sorted(COMPARATOR_AXIOMS)}")
    return errors


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--root", type=Path, default=Path.cwd())
    parser.add_argument("--key", required=True)
    args = parser.parse_args(argv)
    errors = check(args.root.resolve(), args.key)
    if errors:
        print(f"GUARD_FAIL comparator_axioms {args.key}")
        for error in errors:
            print(f"- {error}")
        return 1
    print(f"GUARD_OK comparator_axioms {args.key}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
