import hashlib
import json
import sys
import tempfile
import unittest
from pathlib import Path

GUARDS = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(GUARDS))
import lint_forbidden as L  # noqa: E402

FIX = Path(__file__).resolve().parent / "fixtures_A"
EXPECTED = json.loads((FIX / "expected.json").read_text())

LAKEFILE = """import Lake
open Lake DSL
package «p»
@[default_target]
lean_lib «Proj» where
  globs := #[.andSubmodules `Proj]
"""
EMPTY_MANIFEST = {"schema_version": 1, "manifest_state": "AUTHOR_APPROVED",
                  "seal_limits": {"max_body_lines": 3, "max_body_bytes": 240}, "anchors": []}


def rules(text, allowed=frozenset()):
    return {v.split(":", 2)[2] for v in L.lint_text(text, "f.lean", set(allowed))}


# Shortest match of each alternative of the TOKEN_RULES patterns not built with `_tok`.
HAND_RULE_ALTERNATIVES = {
    "set_option_debug": ["set_option debug."],
    "eval_command": ["#eval", "#eval!", "#exec", "#guard_msgs", "#guard_expr", "#guard"],
    "meta": ["meta"], "declare_": ["declare_"], "register_": ["register_"], "builtin_": ["builtin_"],
}


class FixtureRules(unittest.TestCase):
    def test_every_fixture(self):
        for name, rule in sorted(EXPECTED.items()):
            got = rules((FIX / name).read_text())
            if rule is None:
                self.assertEqual(got, set(), name)
            else:
                self.assertIn(rule, got, name)

    def test_rule_coverage(self):
        covered = {r for r in EXPECTED.values() if r}
        required = {rule for rule, _ in L.TOKEN_RULES if rule not in
                    {"initialize", "declare_syntax_cat"}} | {"sorry"}
        self.assertFalse(required - covered, required - covered)

    def test_rule_literals_cover_every_alternative(self):
        """The literal prefilter is exact only if every match contains a listed literal."""
        tok = __import__("re").compile(r"^\(\?<!\[\\w'\]\)\(\?:(.*)\)\(\?!\[\\w'\]\)$")
        for rule, pattern in L.TOKEN_RULES:
            lits = L.RULE_LITERALS[rule]
            m = tok.match(pattern.pattern)
            if m is None:  # hand-written pattern: every alternative, spelled out (by inspection)
                for sample in HAND_RULE_ALTERNATIVES[rule]:
                    self.assertTrue(pattern.search(sample), (rule, sample))
                    self.assertTrue(any(l in sample for l in lits), (rule, sample))
                continue
            for alt in m.group(1).split("|"):
                self.assertTrue(any(l in alt.replace("\\.", ".") for l in lits), (rule, alt))

    def test_masking_preserves_offsets(self):
        text = 'a "s\\"x" -- c\n/- /- n -/ -/ b r"q" \'x\''
        self.assertEqual(len(L.mask(text)), len(text))
        self.assertEqual(L.mask(text).count("\n"), text.count("\n"))

    def test_line_numbers(self):
        out = L.lint_text("module\n\n\naxiom a : False\n", "f.lean", set())
        self.assertEqual(out, ["f.lean:4:axiom"])

    def test_sorry_after_string_still_caught(self):
        self.assertIn("sorry", rules('module\ndef s := "x"; example : True := by sorry\n'))


class Masker(unittest.TestCase):
    def kept(self, text):
        return L.mask(text)

    def test_guillemet_is_identifier_not_opener(self):
        for ident in ('«q"»', "«c/-»", "«--»", "«a'b»", "«r#\"»"):
            m = self.kept(f"def {ident} := 1 sorry")
            self.assertIn("sorry", m, ident)
        self.assertNotIn("sorry", self.kept("def «sorry» := 1"))

    def test_interpolation_parts_are_code(self):
        self.assertIn("sorry", self.kept('s!"a {(sorry : Nat)} b"'))
        self.assertIn("sorry", self.kept('x "a {f "n {sorry}"} b"'))
        self.assertNotIn("sorry", self.kept('s!"a sorry {1} sorry"'))
        self.assertNotIn("sorry", self.kept('s!"a \\{sorry} b"'))
        self.assertIn("sorry", self.kept('s!"{ {x := 1}.x + (sorry : Nat) }"'))

    def test_primes_are_not_char_literals(self):
        # Lean's tokenizer: `''` is never a char literal; `'` after an identifier char or a
        # primed-notation symbol (`∑'`, `∏'`, `⨆'`) is part of that token.
        for code in ("f '' S", "f ⁻¹' (f '' S)", "∑' n, a n", "∏' n, a n", "⨆' i, f i",
                     "⨅' i, f i", "∑'[L] n, a n", "h' x'' ι' ℘' Σₗ' x₁'"):
            self.assertEqual(self.kept(code + " sorry"), code + " sorry", code)
        self.assertIn("sorry", self.kept("f '' S; def c := '\"'; sorry"))
        self.assertIn("sorry", self.kept("∑' n, a n; def c := '\\''; sorry"))

    def test_char_literals_still_masked(self):
        for lit in ("'a'", "'\\n'", "'\\x41'", "'\\''", "'\"'", "'\\u{3B1}'", "'α'"):
            m = self.kept(f"def c := {lit} sorry")
            self.assertNotIn(lit, m, lit)
            self.assertIn("sorry", m, lit)
        self.assertNotIn("sorry", self.kept("f '' S \"sorry\" -- sorry"))

    def test_unrecognized_quote_still_fails_closed(self):
        for bad in ("def s := ) 'abc", "f '' S ) 'abc", "x := 'ab'"):
            with self.assertRaises(L.Unlintable, msg=bad):
                L.mask(bad)

    def test_raw_char_nested(self):
        self.assertNotIn("sorry", self.kept('r#"a "sorry" b"# '))
        self.assertIn("sorry", self.kept("'\"' sorry"))
        self.assertIn("sorry", self.kept("'\\'' sorry"))
        self.assertNotIn("sorry", self.kept("/- a /- b -/ sorry -/"))
        self.assertIn("sorry", self.kept("/- a /- b -/ -/ sorry"))
        self.assertNotIn("sorry", self.kept("/-- doc sorry -/ /-! sorry -/ -- sorry"))
        self.assertIn("x'", self.kept("x' sorry"))

    def test_fail_closed(self):
        for bad in ('"abc', "/- abc", "«abc", 's!"{ 1', "def r := r#\"abc\"", ") 'abc", "(a)'"):
            with self.assertRaises(L.Unlintable, msg=bad):
                L.mask(bad)

    def test_lint_text_reports_unlintable_with_line(self):
        out = L.lint_text("module\n\ndef s := \"abc\n", "f.lean", set())
        self.assertEqual(out, ["f.lean:3:unlintable:unterminated-string"])

    def test_real_world_snippets(self):
        text = ("module\npublic section\nnamespace A\n/-- doc -/\ntheorem foo' (x : Nat) : x = x := by\n"
                "  simp [Nat.succ_eq_add_one] -- c\n  rfl\ndef s := s!\"{x}-{y}\"\nend A\n")
        self.assertEqual(L.lint_text(text, "f.lean", set()), [])


class Tree(unittest.TestCase):
    def make(self, files, manifest=EMPTY_MANIFEST, extra_dirs=()):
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

    def run_lint(self, root):
        return L.run(root, root / "m.json", allowed_roots=("Proj",))

    def test_clean(self):
        root = self.make({"Proj.lean": "module\n", "Proj/A.lean": "module\ndef x := 1\n"})
        code, v, n = self.run_lint(root)
        self.assertEqual((code, v, n), (0, [], 3))  # incl. lakefile.lean

    def test_empty_file_set(self):
        code, v, n = self.run_lint(self.make({}))
        self.assertEqual((code, n), (0, 1))  # only lakefile.lean

    def test_cli_messages(self):
        import contextlib
        import io
        for files, code in (({}, 0), ({"Proj/A.lean": "module\n"}, 0), ({"Proj/A.lean": "module\naxiom a : False\n"}, 1)):
            root = self.make(files)
            buf = io.StringIO()
            with contextlib.redirect_stdout(buf):
                self.assertEqual(L.main(["--root", str(root), "--manifest", "m.json", "--allowed-root", "Proj"]), code)
            self.assertEqual(buf.getvalue().splitlines()[0],
                             "GUARD_OK lint_forbidden" if code == 0 else "GUARD_FAIL lint_forbidden")

    def test_untracked_and_nested_scanned(self):
        root = self.make({"Proj/Deep/Er/B.lean": "module\nunsafe def x := 1\n"})
        code, v, _ = self.run_lint(root)
        self.assertEqual(code, 1)
        self.assertEqual(v, ["Proj/Deep/Er/B.lean:2:unsafe"])

    def test_only_three_top_level_dirs_excluded(self):
        root = self.make({".git/X.lean": "axiom a : False",
                          ".lake/X.lean": "axiom a : False",
                          "source/X.lean": "axiom a : False",
                          "Proj/A.lean": "module\n"})
        code, v, n = self.run_lint(root)
        self.assertEqual((code, v, n), (0, [], 2))

    def test_files_outside_library_roots_are_linted(self):
        for rel in ("Other/X.lean", "IsotropicDrift/X.lean", "X.lean", "scripts/Y.lean", "Proj/source/Z.lean",
                    "Proj/.lake/Z.lean", "archive-copy/X.lean", "sub/source/X.lean"):
            root = self.make({rel: "module\naxiom a : False\n", "Proj/A.lean": "module\n"})
            code, v, _ = self.run_lint(root)
            self.assertEqual((code, v), (1, [f"{rel}:2:axiom"]), rel)

    def test_symlinks_fail(self):
        root = self.make({"Proj/A.lean": "module\n", "real/X.lean": "module\n"})
        (root / "Proj" / "link").symlink_to(root / "real", target_is_directory=True)
        (root / "Proj" / "L.lean").symlink_to(root / "real" / "X.lean")
        code, v, _ = self.run_lint(root)
        self.assertEqual(code, 1)
        self.assertIn("Proj/link:0:symlinked-directory", v)
        self.assertIn("Proj/L.lean:0:symlinked-lean-file", v)

    def test_lakefile_linted_for_options(self):
        for extra in ("\npackage «q» where\n  leanOptions := #[⟨`maxHeartbeats, (0 : Nat)⟩]\n",
                      "\npackage «q» where\n  moreLeanArgs := #[\"-DmaxHeartbeats=0\"]\n",
                      "\npackage «q» where\n  leanOptions := #[⟨`synthInstance.maxHeartbeats, 0⟩]\n",
                      "\npackage «q» where\n  leanOptions := #[⟨`debug.skipKernelTC, true⟩]\n",
                      "\npackage «q» where\n  leanOptions := #[⟨`maxRecDepth, 9⟩]\n",
                      "\nrun_cmd pure ()\n"):
            root = self.make({"Proj/A.lean": "module\n"})
            (root / "lakefile.lean").write_text(LAKEFILE + extra)
            code, v, _ = self.run_lint(root)
            self.assertEqual(code, 1, extra)
            self.assertTrue(all(x.startswith("lakefile.lean:") for x in v), v)

    def test_lakefile_lib_outside_project_fails(self):
        extras = {
            "indented": "\n /- extra library -/ lean_lib MutEvil\n",
            "srcdir": "\nlean_lib MutEvil where\n  srcDir := \"source\"\n",
            "srcdir_dotdot": "\nlean_lib Proj2 where\n  srcDir := \"Proj/../source\"\n  roots := #[`Proj]\n",
            "roots": "\nlean_lib «Z» where\n  roots := #[`Evil]\n",
            "globs": "\nlean_lib «Z» where\n  globs := #[.andSubmodules `Evil]\n",
            "mixed_roots": "\nlean_lib «Z» where\n  roots := #[`Proj, `Evil.Sub]\n",
            "exe": "\nlean_exe evil where\n  root := `Proj\n",
            "nonliteral_srcdir": "\nlean_lib Proj3 where\n  srcDir := foo\n",
            "weird_roots": "\nlean_lib Proj4 where\n  roots := #[mkName \"Evil\"]\n",
            "target": "\ntarget foo : Unit := pure ()\n",
        }
        for name, extra in extras.items():
            root = self.make({"Proj/A.lean": "module\n"})
            (root / "lakefile.lean").write_text(LAKEFILE + extra)
            code, v, _ = self.run_lint(root)
            self.assertEqual(code, 1, name)

    def test_lakefile_inside_project_allowed(self):
        root = self.make({"Proj/A.lean": "module\n"})
        (root / "lakefile.lean").write_text(
            LAKEFILE + "\nlean_lib «Proj2» where\n  srcDir := \"Proj/sub\"\n  roots := #[`Proj.Sub]\n")
        self.assertEqual(self.run_lint(root)[0], 0)

    def test_second_lakefile_fails(self):
        root = self.make({"Proj/A.lean": "module\n"})
        (root / "lakefile.toml").write_text("name = \"x\"\n")
        self.assertEqual(self.run_lint(root)[0], 1)

    def test_unreadable_manifest_fails(self):
        root = self.make({"Proj/A.lean": "module\n"})
        (root / "m.json").write_text("{")
        self.assertEqual(self.run_lint(root)[0], 1)

    # ---- DRAFT_SORRY authorization -------------------------------------------------
    def draft(self, body="by sorry", extra=""):
        text_pre = ("module\n\n-- FROZEN_ANCHOR_PREFIX_BEGIN\npublic import Proj.Impl\n"
                    "public section\ntheorem Proj.t : True :=\n-- FROZEN_ANCHOR_PROOF_BEGIN\n")
        text_body = f"  {body}\n"
        text_suf = "-- FROZEN_ANCHOR_PROOF_END\n-- FROZEN_ANCHOR_SUFFIX_BEGIN\n-- FROZEN_ANCHOR_SUFFIX_END\n"
        h = lambda s: hashlib.sha256(s.encode()).hexdigest()
        text = text_pre + text_body + text_suf + extra
        rel = "Proj/Frozen/T.lean"
        anchor = {
            "id": "A", "kind": "theorem", "export": "Proj.t", "path": rel, "state": "DRAFT_SORRY",
            "author_approval": {"approved_by": "x", "approved_at": "x", "approval_ref": "x", "approval_version": "x"},
            "source": {"revision": "x", "range": "x"}, "contract": {"id": "x", "version": "x"},
            "abi_sha256": h("abi"), "definition_closure": [],
            "split_policy": {"source_group": "g", "mode": "NOT_SPLIT", "ruling_ref": "r"},
            "implementation": {"module": "Proj.Impl", "export": "Proj.impl"},
            "prefix_sha256": h(text_pre), "suffix_sha256": h(text_suf + extra),
            "draft_allowlist": {"frozen_paths": [rel], "audit_paths": []},
        }
        manifest = dict(EMPTY_MANIFEST, anchors=[anchor])
        return rel, text, manifest

    def test_authorized_bare_sorry_in_draft_region(self):
        rel, text, manifest = self.draft()
        root = self.make({rel: text, "Proj/Impl.lean": "module\n"}, manifest)
        code, v, n = self.run_lint(root)
        self.assertEqual(v, [])
        self.assertEqual(code, 0)

    def test_sorry_outside_region_in_same_file_fails(self):
        rel, text, manifest = self.draft(extra="example : True := by sorry\n")
        # suffix hash is computed over `extra`, so the manifest is internally consistent
        root = self.make({rel: text, "Proj/Impl.lean": "module\n"}, manifest)
        code, v, _ = self.run_lint(root)
        self.assertEqual(code, 1)
        self.assertTrue(any(x.endswith(":sorry") for x in v), v)

    def test_sorry_in_other_file_fails_even_with_draft_anchor(self):
        rel, text, manifest = self.draft()
        root = self.make({rel: text, "Proj/Impl.lean": "module\nexample : True := by sorry\n"}, manifest)
        self.assertEqual(self.run_lint(root)[0], 1)

    def test_admit_never_authorized(self):
        rel, text, manifest = self.draft(body="by admit")
        root = self.make({rel: text, "Proj/Impl.lean": "module\n"}, manifest)
        self.assertEqual(self.run_lint(root)[0], 1)

    def test_tampered_frozen_prefix_authorizes_nothing(self):
        rel, text, manifest = self.draft()
        root = self.make({rel: text.replace("public section", "public section\n"), "Proj/Impl.lean": "module\n"},
                         manifest)
        code, v, _ = self.run_lint(root)
        self.assertEqual(code, 1)
        self.assertTrue(any("drift" in x or "sorry" in x for x in v))

    def test_nonbare_draft_body_fails(self):
        rel, text, manifest = self.draft(body="by exact (sorry : True)")
        root = self.make({rel: text, "Proj/Impl.lean": "module\n"}, manifest)
        self.assertEqual(self.run_lint(root)[0], 1)


if __name__ == "__main__":
    unittest.main()
