#!/usr/bin/env python3
"""Run the vendored frozen-anchor checks incrementally against a trusted base."""
from __future__ import annotations

import argparse
import json
import sys
from functools import cached_property
from pathlib import Path

from check_frozen_anchors import Guard
from check_imports import parse_import_modules
from common import changed_files, comparator_fixed_paths
from lint_forbidden import lint_files


class ChangedGuard(Guard):
    def __init__(self, root: Path, selected: set[Path]) -> None:
        super().__init__(root)
        self.files = lint_files(root)[0]
        self.selected = selected

    def project_files(self) -> list[Path]:
        return sorted(self.selected.intersection(self.files))

    @cached_property
    def graph(self) -> tuple[dict[str, Path], dict[str, set[str]]]:
        modules = {self.module_name(path): path for path in self.files}
        graph = {}
        for module, path in modules.items():
            imports = parse_import_modules(self.read_utf8(path), header_only=True)
            graph[module] = {name for _, parts in imports if (name := ".".join(parts)) in modules}
        return modules, graph

    def project_module_graph(self) -> tuple[dict[str, Path], dict[str, set[str]]]:
        return self.graph

    def check_draft_quarantine(self, parsed: list[tuple[dict, Path, Path | None]]) -> None:
        drafts = [(frozen, impl) for anchor, frozen, impl in parsed if anchor["state"] == "DRAFT_SORRY"]
        if not drafts:
            return
        modules, graph = self.graph
        reverse: dict[str, set[str]] = {}
        for current, imports in graph.items():
            for imported in imports:
                reverse.setdefault(imported, set()).add(current)
        seen: set[str] = set()
        pending = [self.module_name(path) for pair in drafts for path in pair if path is not None]
        while pending:
            current = pending.pop()
            if current not in seen:
                seen.add(current)
                pending.extend(reverse.get(current, ()))
        # Preserve global quarantine even when an unchanged file gains a new
        # transitive import through a changed file.
        selected = self.selected
        try:
            self.selected = selected | {modules[m] for m in seen if m in modules}
            super().check_draft_quarantine(parsed)
        finally:
            self.selected = selected


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--root", required=True, type=Path)
    parser.add_argument("--manifest", required=True, type=Path)
    parser.add_argument("--changed", required=True, metavar="BASE")
    args = parser.parse_args()
    root = args.root.resolve()
    try:
        guard = ChangedGuard(root, changed_files(root, args.changed) | comparator_fixed_paths(root))
        guard.check(json.loads(args.manifest.read_text(encoding="utf-8")))
        errors = guard.errors
    except (OSError, ValueError, KeyError) as exc:
        errors = [str(exc)]
    if errors:
        print("FROZEN-ANCHOR GUARD FAILED:", file=sys.stderr)
        for error in errors:
            print(f"- {error}", file=sys.stderr)
        return 1
    print("FROZEN-ANCHOR GUARD OK")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
