"""Changed-file, signature and trusted-export tests with disposable Git trees."""
from __future__ import annotations

import sys
import tempfile
import unittest
from pathlib import Path

from test_lint_forbidden import GUARDS
from check_imports import check as check_imports
from common import changed_files
from interface_check import classify, signatures
from kernel_replay import changed_modules, lib_modules
from run_mutations import package, draft, fixture_revision, run, write


class Interfaces(unittest.TestCase):
    def test_namespaces_scopes_and_proofs(self):
        old = """module
namespace Proj
@[expose] public section
/-- old -/
theorem t (n : Nat := 1) : n = n := by
  rfl
private def p := 1
abbrev value : Nat := 2
structure S where
  field : Nat
end
theorem hidden : True := trivial
end Proj
"""
        new = old.replace("old -/", "new /- nested -/ -/").replace("  rfl", "  exact rfl")
        new = new.replace("def p := 1", "def p := 3").replace("True := trivial", "False := by sorry")
        self.assertEqual(classify(old, new), ([], []))
        new = new.replace("abbrev value : Nat := 2", "abbrev value : Nat := 12")
        new = new.replace("  field : Nat", "  field : String")
        new += "\npublic def added := 1\n"
        self.assertEqual(classify(old, new), (["Proj.S", "Proj.value"], ["added"]))

    def test_absolute_value_and_open_wrapper(self):
        old = "module\nopen Nat in public theorem t (x : Int) : |x| = 0 := by rfl\n"
        self.assertEqual(classify(old, old.replace("= 0", "= 1")), (["t"], []))

    def test_declaration_removal_and_multiline_attribute(self):
        source = "module\nnamespace A\n@[simp]\npublic theorem «two.words» : True := trivial\nend A\n"
        self.assertEqual(list(signatures(source)), ["A.«two.words»"])
        self.assertEqual(classify(source, "module\n"), (["A.«two.words»"], []))

    def test_preserves_body_literals_and_private_proofs(self):
        old = 'module\npublic def s := "a b"\nprivate theorem p : True := trivial\n'
        self.assertEqual(classify(old, old.replace("a b", "a  b")), (["s"], []))
        self.assertEqual(classify(old, old.replace(':= "a b"', ':=\n  "a b"')), ([], []))


class Selection(unittest.TestCase):
    def setUp(self):
        work = tempfile.TemporaryDirectory()
        self.addCleanup(work.cleanup)
        self.top = Path(work.name)
        self.root = self.top / "nested"
        package(self.root, "Proj", with_draft=False)
        self.base = fixture_revision(self.top)

    def test_base_relative_paths_untracked_and_modified(self):
        write(self.root, "Proj/Good.lean", "module\npublic theorem good : False := by sorry\n")
        write(self.root, "Proj/New File.lean", "module\n")
        write(self.top, "outside.lean", "module\n")
        self.assertEqual(changed_files(self.root, self.base),
                         {self.root / "Proj/Good.lean", self.root / "Proj/New File.lean"})
        self.assertEqual(changed_files(self.root, self.base, modified_only=True),
                         {self.root / "Proj/Good.lean"})
        self.assertEqual(changed_modules(self.root, self.base), ["Proj/Good", "Proj/New File"])
        output = run(self.root, sys.executable, "-B", str(GUARDS / "interface_check.py"), "--changed", self.base)
        self.assertEqual(output.splitlines(), ["Proj/Good.lean: CHANGED/REMOVED good", "INTERFACE breaking"])
        run(self.root, sys.executable, "-B", str(GUARDS / "interface_check.py"), "--changed", self.base,
            "--forbid-breaking", expected="INTERFACE breaking")

    def test_incremental_quarantine_catches_an_unchanged_importer(self):
        draft(self.root, "Proj")
        write(self.root, "Proj/Mid.lean", "module\n")
        write(self.root, "Proj/Use.lean", "module\nimport Proj.Mid\n")
        base = fixture_revision(self.top)
        write(self.root, "Proj/Mid.lean", "module\npublic import\n  Proj.Frozen.Draft\n")
        errors = check_imports(self.root, self.root / "frozen-anchors.json", None, base)
        self.assertIn("Proj/Use.lean:0:imports-draft-anchor:Proj.Frozen.Draft", errors)

    def test_full_requires_dotted_source_artifact_and_ignores_orphans(self):
        write(self.root, "Proj/P.Q.lean", "module\n")
        lib = ".lake/build/lib/lean/"
        for name in ("Proj", "Proj/Good", "Proj/P/Q", "Proj/Orphan"):
            write(self.root, lib + name + ".olean", "")
        with self.assertRaisesRegex(SystemExit, "unbuilt.*Proj/P.Q.lean"):
            lib_modules(self.root)
        write(self.root, lib + "Proj/P.Q.olean", "")
        self.assertEqual(lib_modules(self.root), ["Proj", "Proj/Good", "Proj/P.Q"])

    def test_static_candidate_guard_and_pin_changes_fail(self):
        # Exercise the export without needing a Lean toolchain for the pin/trust failures.
        draft(self.root, "Proj")
        write(self.root, "scripts/guards/static_checks.sh", "echo STATIC_PASSED\n")
        base = fixture_revision(self.top)
        cmd = ["bash", str(GUARDS / "land_static.sh"), "--base", base]
        self.assertIn("STATIC_PASSED", run(self.root, *cmd))
        write(self.root, "lakefile.lean", "malicious edit\n")
        run(self.root, *cmd, expected="STATIC_FAILED: check_pins")
        write(self.root, "scripts/guards/static_checks.sh", "exit 0\n")
        run(self.root, *cmd, expected="STATIC_FAILED: guard_integrity")


if __name__ == "__main__":
    unittest.main()
