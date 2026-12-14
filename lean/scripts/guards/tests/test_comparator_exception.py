"""Test a configured Comparator exception and the empty production configuration."""
import json
import shutil
import sys
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch

GUARDS = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(GUARDS))
import common as C  # noqa: E402
import lint_forbidden as L  # noqa: E402
from check_frozen_anchors import Guard  # noqa: E402

PACKAGE = GUARDS.parents[1]
KEYS = ("Poisson", "WhiteNoise")
FIXTURE_POLICY = {
    "COMPARATOR_KEYS": KEYS,
    "COMPARATOR_CHALLENGES": tuple(f"Comparator/{key}/Challenge.lean" for key in KEYS),
    "COMPARATOR_CONFIGS": tuple(f"Comparator/{key}/comparator.json" for key in KEYS),
    "COMPARATOR_SOURCES": tuple(f"Comparator/{key}/{name}.lean" for key in KEYS
                                for name in ("Challenge", "SolutionBasic", "Solution")),
    "COMPARATOR_THEOREMS": {key: (f"FPPFluctuationsChallenge.{key.lower()}",) for key in KEYS},
}
FIXTURE_POLICY["COMPARATOR_MODULE_SPECS"] = frozenset(
    name.removesuffix(".lean") for name in FIXTURE_POLICY["COMPARATOR_SOURCES"])


def start_patch(test, module, **values):
    overrides = patch.multiple(module, **values)
    overrides.start()
    test.addCleanup(overrides.stop)


STANZA = "lean_lib «Comparator» where\n  globs := #[.submodules `Comparator]\n"
LAKEFILE = ("import Lake\nopen Lake DSL\npackage «p»\n@[default_target]\nlean_lib «FPPFluctuations» where\n"
            "  globs := #[.andSubmodules `FPPFluctuations]\n\n" + STANZA)


def short(key):
    return C.COMPARATOR_THEOREMS[key][0].rsplit(".", 1)[-1]


def challenge(key):
    return ("module\npublic section\nnamespace FPPFluctuationsChallenge\n"
            f"theorem {short(key)} : (1 : Nat) = 1 := by\n  sorry\nend FPPFluctuationsChallenge\n")


EMPTY_MANIFEST = {"schema_version": 1, "manifest_state": "AUTHOR_APPROVED",
                  "seal_limits": {"max_body_lines": 3, "max_body_bytes": 240}, "anchors": []}


def config(key, **over):
    data = {"challenge_module": f"Comparator.{key}.Challenge", "solution_module": f"Comparator.{key}.Solution",
            "theorem_names": list(C.COMPARATOR_THEOREMS.get(key, ("t",))), "definition_names": [],
            "permitted_axioms": ["propext", "Quot.sound", "Classical.choice"], "enable_nanoda": True}
    data.update(over)
    return data


def write(root, rel, text):
    path = root / rel
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(text, encoding="utf-8")


def lint_problems(root):
    return L.run(root, root / "frozen-anchors.json")[1]


def frozen_problems(root):
    guard = Guard(root)
    guard.check_all_sorries()
    return guard.errors


class Synthetic(unittest.TestCase):
    """A toy package with the two Challenges; each test breaks one condition."""

    def setUp(self):
        start_patch(self, C, **FIXTURE_POLICY)
        start_patch(self, L, COMPARATOR_SOURCES=C.COMPARATOR_SOURCES)
        self._tmp = tempfile.TemporaryDirectory()
        self.root = Path(self._tmp.name).resolve()
        write(self.root, "lakefile.lean", LAKEFILE)
        write(self.root, "frozen-anchors.json", json.dumps(EMPTY_MANIFEST))
        write(self.root, "FPPFluctuations/Foo.lean", "module\npublic section\ntheorem foo : True := trivial\n")
        for key in KEYS:
            write(self.root, f"Comparator/{key}/Challenge.lean", challenge(key))
            write(self.root, f"Comparator/{key}/SolutionBasic.lean", "module\n")
            write(self.root, f"Comparator/{key}/Solution.lean", "module\npublic import Comparator." + key + ".SolutionBasic\n")
            write(self.root, f"Comparator/{key}/comparator.json", json.dumps(config(key)))

    def tearDown(self):
        self._tmp.cleanup()

    def assert_accepted(self):
        self.assertEqual(lint_problems(self.root), [])
        self.assertEqual(frozen_problems(self.root), [])

    def assert_rejected(self):
        self.assertTrue(lint_problems(self.root), "lint_forbidden accepted")
        self.assertTrue(frozen_problems(self.root), "check_frozen_anchors accepted")

    def edit(self, rel, fn):
        path = self.root / rel
        path.write_text(fn(path.read_text()), encoding="utf-8")

    def set_config(self, key="WhiteNoise", **over):
        write(self.root, f"Comparator/{key}/comparator.json", json.dumps(config(key, **over)))

    def test_baseline_accepted(self):
        self.assert_accepted()

    def test_fixed_tuple(self):
        self.assertEqual(C.COMPARATOR_CHALLENGES, tuple(f"Comparator/{k}/Challenge.lean" for k in KEYS))

    # -- conditions on the file
    def test_second_sorry(self):
        self.edit("Comparator/WhiteNoise/Challenge.lean", lambda t: t + "theorem u : (2 : Nat) = 2 := by\n  sorry\n")
        self.assert_rejected()

    def test_sorry_in_comment_does_not_count_but_is_harmless(self):
        self.edit("Comparator/WhiteNoise/Challenge.lean", lambda t: t + "-- sorry\n/- sorry -/\n")
        self.assert_accepted()

    def test_no_sorry_still_accepted(self):
        self.edit("Comparator/WhiteNoise/Challenge.lean", lambda t: t.replace("sorry", "rfl"))
        self.assert_accepted()

    def test_admit(self):
        self.edit("Comparator/WhiteNoise/Challenge.lean", lambda t: t + "theorem u : (2 : Nat) = 2 := by\n  admit\n")
        self.assert_rejected()

    def test_sorryAx_string(self):
        self.edit("Comparator/WhiteNoise/Challenge.lean", lambda t: t + "theorem u : (2 : Nat) = 2 := sorryAx _ false\n")
        self.assertTrue(lint_problems(self.root))  # a lint_forbidden rule only

    def test_set_option(self):
        self.edit("Comparator/WhiteNoise/Challenge.lean", lambda t: "module\nset_option maxHeartbeats 0\n" + t[len("module\n"):])
        self.assertTrue(lint_problems(self.root))  # a lint_forbidden rule only

    def test_every_key_independent(self):
        for key in KEYS:
            with self.subTest(key=key):
                self.edit(f"Comparator/{key}/Challenge.lean", lambda t: t + "theorem u : (2 : Nat) = 2 := by\n  sorry\n")
                self.assert_rejected()
                rel = f"Comparator/{key}/Challenge.lean"
                self.assertTrue(any(rel in problem for problem in lint_problems(self.root)))
                self.assertTrue(any(rel in problem for problem in frozen_problems(self.root)))
                self.edit(f"Comparator/{key}/Challenge.lean", lambda t: t[: -len("theorem u : (2 : Nat) = 2 := by\n  sorry\n")])
                self.assert_accepted()

    # -- other files
    def test_sorry_in_solution(self):
        self.edit("Comparator/WhiteNoise/Solution.lean", lambda t: t + "theorem u : (2 : Nat) = 2 := by\n  sorry\n")
        self.assert_rejected()

    def test_sorry_in_solution_basic(self):
        self.edit("Comparator/Poisson/SolutionBasic.lean", lambda t: t + "theorem u : (2 : Nat) = 2 := by\n  sorry\n")
        self.assert_rejected()

    def test_sorry_in_project_file(self):
        self.edit("FPPFluctuations/Foo.lean", lambda t: t + "theorem u : (2 : Nat) = 2 := by\n  sorry\n")
        self.assert_rejected()

    # -- comparator.json
    def test_json_missing(self):
        (self.root / "Comparator/WhiteNoise/comparator.json").unlink()
        self.assert_rejected()

    def test_json_unparsable(self):
        write(self.root, "Comparator/WhiteNoise/comparator.json", "{")
        self.assert_rejected()

    def test_json_not_an_object(self):
        write(self.root, "Comparator/WhiteNoise/comparator.json", "[]")
        self.assert_rejected()

    def test_wrong_challenge_module(self):
        self.set_config(challenge_module="Comparator.Poisson.Challenge")
        self.assert_rejected()

    def test_solution_equals_challenge(self):
        self.set_config(solution_module="Comparator.WhiteNoise.Challenge")
        self.assert_rejected()

    def test_solution_other_module(self):
        self.set_config(solution_module="Comparator.WhiteNoise.SolutionBasic")
        self.assert_rejected()

    def test_nanoda_false(self):
        self.set_config(enable_nanoda=False)
        self.assert_rejected()

    def test_nanoda_not_boolean(self):
        self.set_config(enable_nanoda="true")
        self.assert_rejected()

    def test_extra_axiom(self):
        self.set_config(permitted_axioms=["propext", "Quot.sound", "Classical.choice", "sorryAx"])
        self.assert_rejected()

    def test_axioms_subset_accepted(self):
        self.set_config(permitted_axioms=["propext"])
        self.assert_accepted()

    def test_json_symlink(self):
        real = self.root / "elsewhere.json"
        real.write_text(json.dumps(config("WhiteNoise")))
        (self.root / "Comparator/WhiteNoise/comparator.json").unlink()
        (self.root / "Comparator/WhiteNoise/comparator.json").symlink_to(real)
        self.assert_rejected()

    # -- imports of the Challenge
    def import_from(self, rel, line):
        write(self.root, rel, "module\n" + line + "\n")

    def test_imports_of_challenge(self):
        for line in ("import Comparator.WhiteNoise.Challenge", "public import Comparator.WhiteNoise.Challenge",
                     "meta import Comparator.WhiteNoise.Challenge", "import all Comparator.WhiteNoise.Challenge",
                     "public meta import Comparator.WhiteNoise.Challenge", "import Comparator.WhiteNoise.«Challenge»"):
            for rel in ("FPPFluctuations/Bar.lean", "Comparator/WhiteNoise/Solution.lean", "Comparator/Poisson/Solution.lean"):
                with self.subTest(line=line, rel=rel):
                    self.import_from(rel, line)
                    self.assert_rejected()
                    shutil.rmtree(self.root / "FPPFluctuations")
                    write(self.root, "FPPFluctuations/Foo.lean", "module\n")
                    write(self.root, "Comparator/WhiteNoise/Solution.lean", "module\n")
                    write(self.root, "Comparator/Poisson/Solution.lean", "module\n")
                    self.assert_accepted()

    def test_import_of_another_challenge_rejects_only_that_one(self):
        self.import_from("FPPFluctuations/Bar.lean", "import Comparator.Poisson.Challenge")
        self.assertTrue(frozen_problems(self.root))
        self.assertTrue(any("Comparator/Poisson/Challenge.lean" in p for p in lint_problems(self.root)))
        self.assertFalse(any("Comparator/WhiteNoise/Challenge.lean" in p for p in lint_problems(self.root)))

    def test_import_in_comment_is_not_an_import(self):
        self.import_from("FPPFluctuations/Bar.lean", "-- import Comparator.WhiteNoise.Challenge")
        self.assert_accepted()

    # -- placement
    def test_third_challenge_with_own_json(self):
        write(self.root, "Comparator/C/Challenge.lean", challenge("WhiteNoise"))
        write(self.root, "Comparator/C/comparator.json", json.dumps(config("C")))
        self.assertTrue(any("Comparator/C/Challenge.lean" in p for p in lint_problems(self.root)))
        self.assertTrue(any("Comparator/C/Challenge.lean" in p for p in frozen_problems(self.root)))

    def test_challenge_elsewhere_with_json(self):
        write(self.root, "Other/Challenge.lean", challenge("WhiteNoise"))
        write(self.root, "Other/comparator.json", json.dumps(
            config("WhiteNoise", challenge_module="Other.Challenge", solution_module="Other.Solution")))
        self.assertTrue(any("Other/Challenge.lean" in p for p in lint_problems(self.root)))
        self.assertTrue(any("Other/Challenge.lean" in p for p in frozen_problems(self.root)))

    def test_same_path_in_a_different_library(self):
        shutil.move(self.root / "Comparator", self.root / "Other")
        self.assert_rejected()
        # the real path restored but the lakefile has no Comparator library
        shutil.move(self.root / "Other", self.root / "Comparator")
        self.assert_accepted()
        write(self.root, "lakefile.lean", LAKEFILE.replace(STANZA, ""))
        self.assert_rejected()
        write(self.root, "lakefile.lean", LAKEFILE.replace("`Comparator]", "`Other]"))
        self.assert_rejected()
        write(self.root, "lakefile.lean", LAKEFILE.replace("«Comparator»", "«Other»"))
        self.assert_rejected()

    def test_nested_root_prefix(self):
        for key in KEYS:
            shutil.move(self.root / f"Comparator/{key}", self.root / f"FPPFluctuations/{key}")
        shutil.rmtree(self.root / "Comparator")
        self.assert_rejected()

    def test_case_renamed_challenge(self):
        (self.root / "Comparator/WhiteNoise/Challenge.lean").rename(self.root / "Comparator/WhiteNoise/challenge.lean")
        self.assertTrue(any("challenge.lean" in p for p in lint_problems(self.root)))
        self.assertTrue(any("challenge.lean" in p for p in frozen_problems(self.root)))

    def test_case_renamed_directory(self):
        (self.root / "Comparator/WhiteNoise").rename(self.root / "Comparator/whitenoise")
        self.assertTrue(any("Comparator/whitenoise/Challenge.lean" in p for p in lint_problems(self.root)))
        self.assertTrue(any("Comparator/whitenoise/Challenge.lean" in p for p in frozen_problems(self.root)))

    def test_challenge_symlink(self):
        real = self.root / "real.lean"
        real.write_text(challenge("WhiteNoise"))
        (self.root / "Comparator/WhiteNoise/Challenge.lean").unlink()
        (self.root / "Comparator/WhiteNoise/Challenge.lean").symlink_to(real)
        self.assertTrue(lint_problems(self.root))
        self.assertTrue(frozen_problems(self.root))

    def test_json_elsewhere_gives_nothing(self):
        write(self.root, "FPPFluctuations/comparator.json", json.dumps(config("WhiteNoise")))
        write(self.root, "FPPFluctuations/Foo.lean", challenge("WhiteNoise"))
        self.assert_rejected()


    # -- audit findings: lexer gaps (M2), `stop` and `#exit` (m1, n3), duplicate keys (n2), second library (n3)
    def append(self, text, rel="Comparator/WhiteNoise/Challenge.lean"):
        """Add `text`; in a Challenge before its theorem (which must stay the last declaration)."""
        if rel.endswith("Challenge.lean"):
            self.edit(rel, lambda t: t.replace("namespace FPPFluctuationsChallenge\n", text + "namespace FPPFluctuationsChallenge\n", 1))
        else:
            self.edit(rel, lambda t: t + text)

    def test_second_sorry_after_raw_string(self):
        self.edit("Comparator/WhiteNoise/Challenge.lean", lambda t: t + 'def rs : String := r"\\"\ntheorem u : False := by\n  sorry\n')
        self.assert_rejected()

    def test_second_sorry_after_hash_raw_string(self):
        self.edit("Comparator/WhiteNoise/Challenge.lean", lambda t: t + 'def rs : String := r#"a"b"#\ntheorem u : False := by\n  sorry\n')
        self.assert_rejected()

    def test_sorry_in_interpolation(self):
        for prefix in ("s!", "m!", "f!"):
            with self.subTest(prefix=prefix):
                self.edit("Comparator/WhiteNoise/Challenge.lean", lambda t: t + prefix + '"{(sorry : Nat)}"\n')
                self.assert_rejected()

    def test_sorry_inside_string_is_only_text(self):
        self.append('def s : String := "sorry"\ndef t : String := s!"{1} sorry"\n')
        self.assert_accepted()

    def test_helper_span_is_the_single_sorry(self):
        path = self.root / "Comparator/WhiteNoise/Challenge.lean"
        span = C.comparator_sorry_span(self.root, path)
        text = path.read_text()
        self.assertEqual(text[span[0]:span[1]], "sorry")

    def test_frozen_anchors_authorize_only_the_counted_span(self):
        # the other layer's lexer shows a different `sorry` than the helper counted: not authorized
        self.edit("Comparator/WhiteNoise/Challenge.lean", lambda t: t.replace("sorry", "rfl") + 'theorem u : (1:Nat) = 1 := by\n  sorry\n')
        self.assert_rejected()  # the counted sorry is not in the pinned theorem
        self.edit("Comparator/WhiteNoise/Challenge.lean", lambda t: t + 'theorem w : (1:Nat) = 1 := by\n  sorry\n')
        self.assert_rejected()

    def test_primed_and_dotted_identifiers(self):
        self.append("def x'sorry : Nat := 0\n")  # one identifier, not a `sorry` token
        self.assertEqual(lint_problems(self.root), [])
        self.assertTrue(frozen_problems(self.root))  # the stricter layer: its regex sees `sorry`, not the counted span
        self.append("def dotted : Nat := Foo.sorry\n")  # `.sorry` is counted by the lint regex: a second hit
        self.assert_rejected()

    def test_guillemet_names(self):
        self.append("def «sorry» : Nat := 0\n")
        self.assertTrue(lint_problems(self.root))  # the name is read as `sorry`: refused (conservative)
        self.assertTrue(frozen_problems(self.root))

    def test_guillemet_name_without_sorry(self):
        self.append("def «my thing» : Nat := 0\n")
        self.assert_accepted()

    def test_stop_refused_in_all_six(self):
        for key in KEYS:
            for name in ("Challenge", "SolutionBasic", "Solution"):
                with self.subTest(key=key, name=name):
                    rel = f"Comparator/{key}/{name}.lean"
                    original = (self.root / rel).read_text()
                    self.append("theorem u : False := by\n  stop\n  trivial\n", rel)
                    self.assertTrue(any(":stop" in p for p in lint_problems(self.root)), rel)
                    write(self.root, rel, original)
                    self.assert_accepted()

    def test_stop_allowed_elsewhere(self):
        write(self.root, "FPPFluctuations/Foo.lean", "module\npublic section\ntheorem stop : True := trivial\n")
        self.assertEqual(lint_problems(self.root), [])

    def test_exit_refused_in_all_six(self):
        for key in KEYS:
            for name in ("Challenge", "SolutionBasic", "Solution"):
                with self.subTest(key=key, name=name):
                    rel = f"Comparator/{key}/{name}.lean"
                    original = (self.root / rel).read_text()
                    self.append("#exit\n", rel)
                    self.assertTrue(any(":exit_command" in p for p in lint_problems(self.root)), rel)
                    write(self.root, rel, original)

    def test_duplicate_json_key(self):
        text = json.dumps(config("WhiteNoise"))
        write(self.root, "Comparator/WhiteNoise/comparator.json",
              text.replace('"enable_nanoda": true', '"enable_nanoda": false, "enable_nanoda": true'))
        self.assert_rejected()
        write(self.root, "Comparator/WhiteNoise/comparator.json",
              text.replace('"permitted_axioms": [', '"permitted_axioms": ["sorryAx"], "permitted_axioms": ['))
        self.assert_rejected()

    def test_second_library_rooted_at_comparator(self):
        for extra in ("\nlean_lib «Extra» where\n  roots := #[`Comparator.WhiteNoise.Challenge]\n",
                      "\nlean_lib «Extra» where\n  globs := #[.submodules `Comparator]\n",
                      "\nlean_lib «Comparator2» where\n  roots := #[`Comparator]\n"):
            with self.subTest(extra=extra):
                write(self.root, "lakefile.lean", LAKEFILE + extra)
                self.assertTrue(any("lakefile-comparator-stanza" in p
                                    for p in L.lakefile_violations(LAKEFILE + extra)))
                self.assert_rejected()
        write(self.root, "lakefile.lean", LAKEFILE)
        self.assertEqual(L.lakefile_violations(LAKEFILE), [])

    # -- pinned theorem_names and the sorry's location
    def test_theorem_names_pinned(self):
        pinned = list(C.COMPARATOR_THEOREMS["WhiteNoise"])
        for names in (["FPPFluctuationsChallenge.cheap"], pinned + ["FPPFluctuationsChallenge.extra"], [], ["x"] + pinned,
                      [pinned[0].split(".", 1)[1]], pinned[0]):
            with self.subTest(names=names):
                self.set_config("WhiteNoise", theorem_names=names)
                self.assert_rejected()
                from check_lean_modules import check_comparator
                errors: list[str] = []
                check_comparator(self.root, self.root / "Comparator/WhiteNoise/comparator.json", errors, [])
                self.assertTrue(errors)
        self.set_config("WhiteNoise")
        self.assert_accepted()

    def test_sorry_moved_to_another_theorem(self):
        main = short("WhiteNoise")
        for tail in (f"theorem {main} : (1 : Nat) = 1 := rfl\n",):
            text = ("module\npublic section\nnamespace FPPFluctuationsChallenge\n" + tail
                    + "theorem other : (1 : Nat) = 1 := by\n  sorry\nend FPPFluctuationsChallenge\n")
            write(self.root, "Comparator/WhiteNoise/Challenge.lean", text)
            self.assert_rejected()

    def test_sorry_theorem_not_last(self):
        main = short("WhiteNoise")
        text = ("module\npublic section\nnamespace FPPFluctuationsChallenge\n"
                f"theorem {main} : (1 : Nat) = 1 := by\n  sorry\ntheorem other : (1 : Nat) = 1 := rfl\nend FPPFluctuationsChallenge\n")
        write(self.root, "Comparator/WhiteNoise/Challenge.lean", text)
        self.assert_rejected()

    def test_main_theorem_twice_or_missing(self):
        main = short("WhiteNoise")
        write(self.root, "Comparator/WhiteNoise/Challenge.lean", f"module\ntheorem {main}x : True := by\n  sorry\n")
        self.assert_rejected()

    # -- the whole stanza
    def test_stanza_whole_block(self):
        for bad in (STANZA + '  srcDir := "FPPFluctuations"\n', STANZA + "  leanOptions := #[]\n",
                    STANZA + "  roots := #[`Comparator.WhiteNoise.Challenge]\n", STANZA + "  moreLeanArgs := #[]\n",
                    "@[default_target]\n" + STANZA, "/-- doc -/\n" + STANZA, "@[default_target] " + STANZA,
                    STANZA.replace("globs", "srcDir := \"x\"\n  globs")):
            with self.subTest(bad=bad):
                text = LAKEFILE.replace(STANZA, bad)
                self.assertFalse(C.comparator_stanza_ok(text))
                write(self.root, "lakefile.lean", text)
                self.assert_rejected()
        self.assertTrue(C.comparator_stanza_ok(LAKEFILE))
        self.assertTrue(C.comparator_stanza_ok(LAKEFILE + "\n-- end\n"))

    # -- unknown sources
    def test_unknown_source_reported_by_lint(self):
        for rel in ("Comparator/WhiteNoise/Extra.lean", "Comparator.lean", "Comparator/tools/x.lean"):
            with self.subTest(rel=rel):
                write(self.root, rel, "module\n")
                self.assertTrue(any(p.startswith(rel) and "comparator-unknown-source" in p
                                    for p in lint_problems(self.root)))
                self.assertTrue(any("comparator-unknown-source" in p
                                    for p in L.run(self.root, self.root / "frozen-anchors.json")[1]))
                (self.root / rel).unlink()
        self.assert_accepted()

    def test_changed_mode_always_includes_the_fixed_paths(self):
        self.assertEqual(C.comparator_fixed_paths(self.root),
                         {self.root / p for p in (*C.COMPARATOR_CHALLENGES, *C.COMPARATOR_CONFIGS)})


class RealTree(unittest.TestCase):
    """The production package grants no Comparator exceptions."""

    def test_no_comparator_exceptions(self):
        self.assertEqual(C.COMPARATOR_CHALLENGES, ())
        self.assertEqual(C.COMPARATOR_THEOREMS, {})
        self.assertEqual(C.comparator_exclusions(PACKAGE), frozenset())

    def test_lint_forbidden_passes(self):
        code, violations, _count = L.run(PACKAGE, PACKAGE / "frozen-anchors.json")
        self.assertEqual(violations, [])
        self.assertEqual(code, 0)

    def test_check_frozen_anchors_passes(self):
        guard = Guard(PACKAGE)
        guard.check(json.loads((PACKAGE / "frozen-anchors.json").read_text()))
        self.assertEqual(guard.errors, [])

    def test_default_target_excludes_comparator(self):
        text = (PACKAGE / "lakefile.lean").read_text()
        self.assertEqual(text.count("@[default_target]"), 1)
        self.assertTrue(text.split("@[default_target]")[1].lstrip().startswith("lean_lib KPZDirectedLandscape"))
        self.assertEqual(C.comparator_lakefile_blocks(text), [])


if __name__ == "__main__":
    unittest.main()
