"""Regression tests for apostrophes in the frozen-anchor guard."""
import json
import sys
import tempfile
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from check_frozen_anchors import Guard, PLACEHOLDER
from run_mutations import draft

DRAFT_PATH = "Proj/Frozen/Draft.lean"
PROPOSITION = "∀ f : Nat → Nat, (∑' n, f n) = 0"
MUTATED_PROPOSITION = PROPOSITION.replace("= 0", "= (by sorry)")
UNAUTHORIZED = f"unauthorized `sorry` outside manifest-listed DRAFT proof region: {DRAFT_PATH}"


def frozen_fixture(root, proposition):
    draft(root, "Proj", proposition)
    path = root / DRAFT_PATH
    text = path.read_text(encoding="utf-8").replace("  by sorry\n", "  by\n    sorry\n")
    path.write_text(text, encoding="utf-8")
    manifest = json.loads((root / "frozen-anchors.json").read_text(encoding="utf-8"))
    return text, manifest


class FrozenCharacterLiterals(unittest.TestCase):
    def test_primed_sum_keeps_authorized_draft_sorry_visible(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            text, manifest = frozen_fixture(root, PROPOSITION)
            guard = Guard(root)
            guard.check(manifest)
            self.assertEqual(guard.errors, [])
            spans = [match.span() for match in PLACEHOLDER.finditer(guard.code_mask(text))]
            self.assertEqual(spans, sorted(guard.allowed_sorry[(root / DRAFT_PATH).resolve()]))
            self.assertEqual(len(spans), 1)

    def test_primed_sum_cannot_hide_unauthorized_sorry(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            # Hash the mutated statement as approved to test placeholder detection.
            _, manifest = frozen_fixture(root, MUTATED_PROPOSITION)
            guard = Guard(root)
            guard.check(manifest)
            self.assertEqual(guard.errors, [UNAUTHORIZED])

    def test_character_literals_and_primed_identifiers(self):
        literals = ("'a'", "'λ'", r"'\n'", r"'\t'", r"'\r'", r"'\\'", r"'\''",
                    r"""'\"'""", """'"'""", r"'\x41'", r"'\u00e9'")
        for literal in literals:
            with self.subTest(literal=literal):
                context = "f' " + literal + """ x'' "sorry"\nsorry"""
                masked = Guard.code_mask(context)
                self.assertEqual(masked, "f' " + " " * len(literal) + " x''        \nsorry")
                self.assertEqual([m.start() for m in PLACEHOLDER.finditer(masked)],
                                 [context.rindex("sorry")])

    def test_incomplete_or_invalid_literals_stay_visible(self):
        for code in ("∑' n, sorry", "∏' n, sorry", "⨆' n, sorry", "⨅' n, sorry",
                     "'sorry'", "'\nsorry'", "'\rsorry'", r"'\q' sorry",
                     r"'\x4' sorry", r"'\u123' sorry"):
            with self.subTest(code=code):
                self.assertEqual(Guard.code_mask(code), code)
