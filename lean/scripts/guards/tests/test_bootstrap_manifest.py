"""The bootstrap manifest (campaign extension, VENDORED.md): state DRAFT with no anchors.

It must let a package with no frozen declaration pass, and it must authorize nothing: a `sorry`,
`admit`, `axiom` or `constant` anywhere is still refused, and any anchor needs AUTHOR_APPROVED.
"""
import copy
import json
import sys
import tempfile
import unittest
from pathlib import Path

GUARDS = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(GUARDS))
import check_frozen_anchors as F  # noqa: E402
import lint_forbidden as L  # noqa: E402
from test_lint_forbidden import LAKEFILE  # noqa: E402

BOOTSTRAP = {"schema_version": 1, "manifest_state": "DRAFT",
             "seal_limits": {"max_body_lines": 3, "max_body_bytes": 240}, "anchors": []}
ANCHOR = {"id": "x", "kind": "theorem", "path": "Proj/Frozen/X.lean", "export": "Proj.x", "state": "DRAFT_SORRY"}


class Bootstrap(unittest.TestCase):
    def make(self, files, manifest=BOOTSTRAP):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        root = Path(tmp.name)
        (root / "lakefile.lean").write_text(LAKEFILE)
        (root / "m.json").write_text(json.dumps(manifest))
        for rel, text in files.items():
            p = root / rel
            p.parent.mkdir(parents=True, exist_ok=True)
            p.write_text(text)
        return root

    def frozen_errors(self, root, manifest=BOOTSTRAP):
        guard = F.Guard(root)
        guard.check(manifest)
        return guard.errors

    def lint(self, root):
        return L.run(root, root / "m.json", allowed_roots=("Proj",))

    def test_clean_package_passes_both_layers(self):
        root = self.make({"Proj.lean": "module\n", "Proj/A.lean": "module\ntheorem a : True := trivial\n"})
        self.assertEqual(self.frozen_errors(root), [])
        self.assertEqual(self.lint(root)[:2], (0, []))

    def test_bootstrap_authorizes_no_placeholder(self):
        for body in ("theorem a : True := by sorry\n", "theorem a : True := by admit\n",
                     "axiom a : False\n", "theorem a : True := sorry\n"):
            root = self.make({"Proj/A.lean": "module\n" + body})
            self.assertTrue(self.frozen_errors(root), body)
            self.assertEqual(self.lint(root)[0], 1, body)

    def test_draft_with_an_anchor_is_refused(self):
        manifest = dict(copy.deepcopy(BOOTSTRAP), anchors=[ANCHOR])
        root = self.make({"Proj/A.lean": "module\n"}, manifest)
        self.assertTrue(any("AUTHOR_APPROVED" in e for e in self.frozen_errors(root, manifest)))
        code, v, _ = self.lint(root)
        self.assertEqual(code, 1)
        self.assertTrue(any("AUTHOR_APPROVED" in x for x in v), v)

    def test_approved_manifest_must_still_be_nonempty(self):
        manifest = dict(copy.deepcopy(BOOTSTRAP), manifest_state="AUTHOR_APPROVED")
        root = self.make({"Proj/A.lean": "module\n"}, manifest)
        self.assertTrue(any("nonempty" in e for e in self.frozen_errors(root, manifest)))

    def test_other_states_and_extra_fields_are_refused(self):
        for manifest in (dict(BOOTSTRAP, manifest_state="draft"), dict(BOOTSTRAP, manifest_state="BOOTSTRAP"),
                         dict(BOOTSTRAP, extra=1), dict(BOOTSTRAP, schema_version=2),
                         {k: v for k, v in BOOTSTRAP.items() if k != "seal_limits"}):
            self.assertFalse(F.is_bootstrap_manifest(manifest), manifest)
            root = self.make({"Proj/A.lean": "module\n"}, manifest)
            self.assertTrue(self.frozen_errors(root, manifest), manifest)
        self.assertTrue(F.is_bootstrap_manifest(BOOTSTRAP))

    def test_package_manifest_is_the_bootstrap_state(self):
        """The committed manifest of this package is either the bootstrap state or AUTHOR_APPROVED."""
        data = json.loads((GUARDS.parents[1] / "frozen-anchors.json").read_text())
        self.assertTrue(F.is_bootstrap_manifest(data) or data.get("manifest_state") == "AUTHOR_APPROVED")


if __name__ == "__main__":
    unittest.main()
