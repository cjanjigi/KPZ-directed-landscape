"""Whole-package tools exclude exactly the six Comparator modules; imports of Challenges are refused."""
import json
import sys
import tempfile
import unittest
from pathlib import Path

GUARDS = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(GUARDS))
import common as C  # noqa: E402
import check_duplicate_names as D  # noqa: E402
import check_imports as I  # noqa: E402
import comparator_axioms as CA  # noqa: E402
import kernel_replay as K  # noqa: E402
from run_mutations import fixture_revision  # noqa: E402
from test_comparator_exception import FIXTURE_POLICY, start_patch  # noqa: E402

LAKEFILE = ("import Lake\nopen Lake DSL\npackage «p»\n@[default_target]\nlean_lib «Proj» where\n"
            "  globs := #[.andSubmodules `Proj]\n\nlean_lib «Comparator» where\n  globs := #[.submodules `Comparator]\n")


def write(root, rel, text=""):
    path = root / rel
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(text, encoding="utf-8")


class Tree(unittest.TestCase):
    def setUp(self):
        start_patch(self, C, **FIXTURE_POLICY)
        start_patch(self, D, COMPARATOR_SOURCES=C.COMPARATOR_SOURCES)
        self._tmp = tempfile.TemporaryDirectory()
        self.root = Path(self._tmp.name).resolve()
        write(self.root, "lakefile.lean", LAKEFILE)
        write(self.root, "Proj/Good.lean", "module\n")
        self.olean(self.root, "Proj/Good")
        for spec in sorted(C.COMPARATOR_MODULE_SPECS):
            write(self.root, spec + ".lean", "module\n")

    def tearDown(self):
        self._tmp.cleanup()

    @staticmethod
    def olean(root, spec):
        write(root, f".lake/build/lib/lean/{spec}.olean", "")

    def test_fixed_list_is_derived_from_the_challenges(self):
        self.assertEqual(len(C.COMPARATOR_MODULE_SPECS), 6)
        self.assertEqual(C.COMPARATOR_KEYS, ("Poisson", "WhiteNoise"))
        self.assertEqual(C.COMPARATOR_MODULE_SPECS,
                         {f"Comparator/{k}/{n}" for k in ("Poisson", "WhiteNoise")
                          for n in ("Challenge", "SolutionBasic", "Solution")})

    def test_unbuilt_comparator_sources_are_not_a_failure(self):
        self.assertEqual(K.lib_modules(self.root), ["Proj/Good"])

    def test_built_challenge_and_solutions_are_not_counted(self):
        for spec in C.COMPARATOR_MODULE_SPECS:
            self.olean(self.root, spec)
        self.assertEqual(K.lib_modules(self.root), ["Proj/Good"])

    def test_duplicate_name_scan_skips_only_fixed_comparator_sources(self):
        body = "module\npublic theorem repeated : True := trivial\n"
        write(self.root, "Proj/Good.lean", body)
        for spec in C.COMPARATOR_MODULE_SPECS:
            write(self.root, spec + ".lean", body)
        self.assertEqual(D.duplicates(D.lean_files(self.root, [])), {})
        write(self.root, "Comparator/Unexpected.lean", body)
        self.assertEqual(D.duplicates(D.lean_files(self.root, [])),
                         {"repeated": ["Comparator/Unexpected.lean", "Proj/Good.lean"]})

    def test_changed_modules_skip_comparator(self):
        write(self.root, "Proj/Old.lean", "module\n")
        base = fixture_revision(self.root)
        for spec in C.COMPARATOR_MODULE_SPECS:
            write(self.root, spec + ".lean", "module\n-- changed\n")
        write(self.root, "Proj/New.lean", "module\n")
        self.assertEqual(K.changed_modules(self.root, base), ["Proj/New"])

    def test_unknown_comparator_source_fails_closed(self):
        base = fixture_revision(self.root)
        for rel in ("Comparator/C/Challenge.lean", "Comparator/WhiteNoise/Extra.lean", "Comparator/Other.lean",
                    "Comparator/WhiteNoise/Challenge2.lean", "Comparator.lean"):
            with self.subTest(rel=rel):
                write(self.root, rel, "module\n")
                with self.assertRaises(SystemExit):
                    K.lib_modules(self.root)
                with self.assertRaises(SystemExit):
                    K.changed_modules(self.root, base)
                (self.root / rel).unlink()
        self.assertEqual(K.lib_modules(self.root), ["Proj/Good"])

    def test_case_variant_is_not_excluded(self):
        write(self.root, "Comparator/whitenoise/Challenge.lean", "module\n")
        with self.assertRaises(SystemExit):
            K.lib_modules(self.root)

    def test_built_stray_comparator_module_fails(self):
        self.olean(self.root, "Comparator/WhiteNoise/Stray")
        with self.assertRaises(SystemExit):
            K.lib_modules(self.root)

    def test_other_unbuilt_source_still_fails(self):
        write(self.root, "Proj/Unbuilt.lean", "module\n")
        with self.assertRaises(SystemExit):
            K.lib_modules(self.root)


class Imports(unittest.TestCase):
    def setUp(self):
        self._tmp = tempfile.TemporaryDirectory()
        self.root = Path(self._tmp.name).resolve()

    def tearDown(self):
        self._tmp.cleanup()

    def errors(self, rel, header):
        write(self.root, rel, "module\n" + header + "\n")
        return I.comparator_import_errors(self.root, None)

    def test_every_form_of_challenge_import(self):
        forms = ["import Comparator.WhiteNoise.Challenge", "public import Comparator.WhiteNoise.Challenge",
                 "meta import Comparator.WhiteNoise.Challenge", "import all Comparator.WhiteNoise.Challenge",
                 "public meta import Comparator.Poisson.Challenge", "import «Comparator».«WhiteNoise».«Challenge»",
                 "import /- c -/ Comparator.Poisson.Challenge", "import Comparator.WhiteNoise.«Challenge»"]
        for rel in ("Proj/Bar.lean", "Comparator/WhiteNoise/Solution.lean"):
            for form in forms:
                with self.subTest(rel=rel, form=form):
                    out = self.errors(rel, form)
                    self.assertTrue(any("imports-comparator-challenge" in e for e in out), out)

    def test_any_comparator_import_from_outside(self):
        out = self.errors("Proj/Bar.lean", "public import Comparator.WhiteNoise.Solution")
        self.assertEqual([e.split(":", 2)[2].split(":")[0] for e in out], ["imports-comparator-outside"])

    def test_solution_importing_its_basic_is_fine(self):
        self.assertEqual(self.errors("Comparator/WhiteNoise/Solution.lean", "public import Comparator.WhiteNoise.SolutionBasic"), [])

    def test_comment_and_string_are_not_imports(self):
        self.assertEqual(self.errors("Proj/Bar.lean", "-- import Comparator.WhiteNoise.Challenge"), [])

    def test_changed_mode_checks_changed_importer_only(self):
        write(self.root, "lakefile.lean", LAKEFILE)
        write(self.root, "Proj/Bar.lean", "module\n")
        base = fixture_revision(self.root)
        self.assertEqual(I.comparator_import_errors(self.root, base), [])
        write(self.root, "Proj/Bar.lean", "module\nimport Comparator.WhiteNoise.Challenge\n")
        self.assertTrue(I.comparator_import_errors(self.root, base))


class Axioms(unittest.TestCase):
    """Reject invalid configuration before invoking Lean."""

    def setUp(self):
        start_patch(self, CA, COMPARATOR_KEYS=FIXTURE_POLICY["COMPARATOR_KEYS"],
                    COMPARATOR_THEOREMS=FIXTURE_POLICY["COMPARATOR_THEOREMS"])
        start_patch(self, C, **FIXTURE_POLICY)
        self._tmp = tempfile.TemporaryDirectory()
        self.root = Path(self._tmp.name).resolve()

    def tearDown(self):
        self._tmp.cleanup()

    def config(self, key, **over):
        data = {"challenge_module": f"Comparator.{key}.Challenge", "solution_module": f"Comparator.{key}.Solution",
                "theorem_names": list(C.COMPARATOR_THEOREMS[key]), "definition_names": [],
                "permitted_axioms": ["propext", "Quot.sound", "Classical.choice"], "enable_nanoda": True}
        data.update(over)
        write(self.root, f"Comparator/{key}/comparator.json", json.dumps(data))

    def test_unknown_key_and_bad_config(self):
        self.assertTrue(CA.check(self.root, "C"))
        self.assertTrue(CA.check(self.root, "WhiteNoise"))  # no comparator.json
        self.config("WhiteNoise", solution_module="Comparator.Poisson.Solution")
        self.assertTrue(CA.check(self.root, "WhiteNoise"))
        self.config("WhiteNoise", theorem_names=["t; #eval 1"])
        self.assertTrue(CA.check(self.root, "WhiteNoise"))


if __name__ == "__main__":
    unittest.main()
