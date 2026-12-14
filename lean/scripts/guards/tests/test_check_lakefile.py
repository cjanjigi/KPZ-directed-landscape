import contextlib
import hashlib
import io
import sys
import tempfile
import unittest
from pathlib import Path

GUARDS = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(GUARDS))
import check_lakefile as K  # noqa: E402

GOOD = """import Lake
open Lake DSL
package «p» where
  leanOptions := #[⟨`autoImplicit, false⟩]
@[default_target]
lean_lib «Proj» where
  globs := #[.andSubmodules `Proj]
"""


class CheckLakefile(unittest.TestCase):
    def setup(self, text=GOOD, approved=None):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        root = Path(tmp.name)
        (root / "lakefile.lean").write_text(text)
        h = root / "approved.sha256"
        h.write_text((approved if approved is not None else hashlib.sha256(GOOD.encode()).hexdigest()) + "\n")
        return root, h

    def errs(self, text=GOOD, approved=None):
        root, h = self.setup(text, approved)
        return K.check(root, h)

    def test_ok(self):
        self.assertEqual(self.errs(), [])

    def test_hash_mismatch_for_harmless_edit(self):
        e = self.errs(GOOD + "\n-- comment\n")
        self.assertEqual(len(e), 1)
        self.assertIn("hash-mismatch", e[0])

    def test_hash_file_problems(self):
        self.assertTrue(any("malformed" in x for x in self.errs(approved="xyz")))
        root, h = self.setup()
        h.unlink()
        self.assertTrue(any("unreadable" in x for x in K.check(root, h)))

    def test_independent_lint_even_with_matching_hash(self):
        bad = {
            "heartbeats": GOOD.replace("leanOptions := #[", "leanOptions := #[⟨`maxHeartbeats, (0 : Nat)⟩, "),
            "synth": GOOD.replace("leanOptions := #[", "leanOptions := #[⟨`weak.synthInstance.maxHeartbeats, 0⟩, "),
            "debug": GOOD.replace("leanOptions := #[", "leanOptions := #[⟨`debug.skipKernelTC, true⟩, "),
            "recdepth": GOOD.replace("leanOptions := #[", "leanOptions := #[⟨`maxRecDepth, 1⟩, "),
            "moreLeanArgs": GOOD + "\nlean_lib X where\n  moreLeanArgs := #[\"-DmaxHeartbeats=0\"]\n",
            "indented_lib": GOOD + "\n /- c -/ lean_lib MutEvil\n",
            "srcdir": GOOD + "\nlean_lib MutEvil where\n  srcDir := \"source\"\n",
            "srcdir_abs": GOOD + "\nlean_lib Proj2 where\n  srcDir := \"/etc\"\n",
            "roots": GOOD + "\nlean_lib Z where\n  roots := #[`Evil]\n",
            "unterminated": GOOD + "\n/- never closed\n",
            "target": GOOD + "\ntarget t : Unit := pure ()\n",
        }
        for name, text in bad.items():
            root, h = self.setup(text, hashlib.sha256(text.encode()).hexdigest())
            self.assertTrue(K.check(root, h, allowed_roots=("Proj",)), name)

    def test_heartbeat_word_in_comment_is_not_a_violation_but_hash_still_binds(self):
        text = GOOD + "-- maxHeartbeats is forbidden\n"
        root, h = self.setup(text, hashlib.sha256(text.encode()).hexdigest())
        self.assertEqual(K.check(root, h), [])

    def test_second_lakefile(self):
        root, h = self.setup()
        (root / "lakefile.toml").write_text("")
        self.assertEqual(K.check(root, h), ["lakefile.toml:0:second-lakefile"])

    def test_cli(self):
        real_root, _ = self.setup()
        with contextlib.redirect_stdout(io.StringIO()) as out:
            code = K.main(["--root", str(real_root)])
        self.assertEqual((code, out.getvalue().strip()), (0, "GUARD_OK check_lakefile"))
        root, _ = self.setup(GOOD + "\ntarget t : Unit := pure ()\n")
        with contextlib.redirect_stdout(io.StringIO()) as out:
            self.assertEqual(K.main(["--root", str(root)]), 1)
        self.assertTrue(out.getvalue().startswith("GUARD_FAIL check_lakefile"))


if __name__ == "__main__":
    unittest.main()
