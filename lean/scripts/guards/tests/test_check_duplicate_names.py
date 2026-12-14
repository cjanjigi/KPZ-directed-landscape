import sys
import unittest
from pathlib import Path

GUARDS = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(GUARDS))
import check_duplicate_names as c  # noqa: E402


class DuplicateNames(unittest.TestCase):
    def test_same_name_in_two_files_is_reported(self):
        a = ("A.lean", "namespace X\ntheorem foo : True := trivial\nend X\n")
        b = ("B.lean", "namespace X\n@[simp] theorem foo : True := trivial\nend X\n")
        self.assertEqual(c.duplicates([a, b]), {"X.foo": ["A.lean", "B.lean"]})

    def test_other_namespace_private_comment_and_root(self):
        a = ("A.lean", "namespace X\ntheorem foo : True := trivial\nend X\n")
        b = ("B.lean", "namespace Y\ntheorem foo : True := trivial\nend Y\n"
                       "namespace X\nprivate theorem foo : True := trivial\n/- theorem foo -/\n-- theorem foo\nend X\n")
        self.assertEqual(c.duplicates([a, b]), {})
        self.assertEqual(list(c.declarations("namespace X\ntheorem _root_.foo : True := trivial\n")), ["foo"])

    def test_indented_instances_and_irreducible(self):
        text = ("namespace A\n  theorem x : True := trivial\nnoncomputable instance instFoo : T := y\n"
                "instance : T := y\ninstance (priority := low) instBar : T := y\nirreducible_def z : Nat := 0\n  end A\n")
        self.assertEqual(list(c.declarations(text)), ["A.x", "A.instFoo", "A.instBar", "A.z"])


if __name__ == "__main__":
    unittest.main()
