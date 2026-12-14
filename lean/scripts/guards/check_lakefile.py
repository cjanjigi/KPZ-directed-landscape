#!/usr/bin/env python3
"""Independently lint the Lean Lake configuration.

The landing runner pins lakefile.lean to the trusted base. This checker
rejects unsafe Lake options and source roots, and rejects any second
lakefile.toml. Standalone callers can also supply an approved SHA-256.
Success marker: GUARD_OK check_lakefile.
"""
from __future__ import annotations

import argparse
import hashlib
import re
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from lint_forbidden import lakefile_violations  # noqa: E402


def check(root: Path, approved: Path | None = None,
          allowed_roots: tuple[str, ...] | None = None) -> list[str]:
    errors: list[str] = []
    lakefile = root / "lakefile.lean"
    try:
        data = lakefile.read_bytes()
    except OSError as exc:
        return [f"lakefile.lean:0:unreadable ({exc})"]
    if approved is not None:
        try:
            want = approved.read_text(encoding="utf-8").strip()
        except OSError as exc:
            errors.append(f"{approved}:0:approved-hash-unreadable ({exc})")
            want = ""
        if want and not re.fullmatch(r"[0-9a-f]{64}", want):
            errors.append(f"{approved}:0:approved-hash-malformed")
        else:
            got = hashlib.sha256(data).hexdigest()
            if want and got != want:
                errors.append(f"lakefile.lean:0:hash-mismatch (sha256 {got}, approved {want})")
    try:
        text = data.decode("utf-8")
    except UnicodeDecodeError:
        errors.append("lakefile.lean:0:not-utf8")
    else:
        errors.extend(lakefile_violations(text, allowed_roots))
    if (root / "lakefile.toml").exists():
        errors.append("lakefile.toml:0:second-lakefile")
    return errors


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--root", required=True, type=Path)
    parser.add_argument("--approved", type=Path, default=None)
    args = parser.parse_args(argv)
    errors = check(args.root.resolve(), args.approved)
    if errors:
        print("GUARD_FAIL check_lakefile")
        for e in errors:
            print(e)
        return 1
    print("GUARD_OK check_lakefile")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
