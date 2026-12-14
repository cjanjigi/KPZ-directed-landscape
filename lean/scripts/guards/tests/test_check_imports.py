import contextlib
import io
import json
import shutil
import sys
import tempfile
import unittest
from pathlib import Path

GUARDS = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(GUARDS))
import check_imports as C  # noqa: E402
from test_lint_forbidden import EMPTY_MANIFEST, LAKEFILE, Tree  # noqa: E402

PKGS = {
    "mathlib": ("lakefile.lean", "lean_lib «Mathlib» where\n  globs := #[.andSubmodules `Mathlib]\n"),
    "FPPVariance": ("lakefile.lean", "lean_lib CurvatureVariance where\n  globs := #[.andSubmodules `CurvatureVariance]\n\nlean_lib IsotropicVariance where\n  globs := #[.andSubmodules `IsotropicVariance]\n\nlean_lib Audit where\n  globs := #[.submodules `Audit]\n"),
    "AhlbergHoffman": ("lakefile.lean", "lean_lib AhlbergHoffman where\n  globs := #[.andSubmodules `AhlbergHoffman]\n\nlean_lib AhlbergHoffmanTools where\n  globs := #[.submodules `AhlbergHoffmanTools]\n\nlean_lib AhlbergHoffmanAudit where\n  globs := #[.submodules `AhlbergHoffmanAudit]\n"),
    "batteries": ("lakefile.toml", 'name = "batteries"\n\n[[lean_lib]]\nname = "Batteries"\n'),
    "aesop": ("lakefile.toml", 'name = "aesop"\n\n[[lean_lib]]\nname = "Aesop"\n'),
}


class Imports(unittest.TestCase):
    def make(self, files, manifest=EMPTY_MANIFEST, pkgs=PKGS):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        root = Path(tmp.name)
        (root / "lakefile.lean").write_text(LAKEFILE)
        (root / "frozen-anchors.json").write_text(json.dumps(manifest))
        (root / "lake-manifest.json").write_text(json.dumps(
            {"packagesDir": ".lake/packages", "packages": [{"name": n} for n in PKGS]}))
        for name, (fname, text) in pkgs.items():
            d = root / ".lake/packages" / name
            d.mkdir(parents=True)
            (d / fname).write_text(text)
        for rel, text in files.items():
            p = root / rel
            p.parent.mkdir(parents=True, exist_ok=True)
            p.write_text(text)
        return root

    def errs(self, root, runner=None):
        return C.check(root, root / "frozen-anchors.json", deps_runner=runner)

    # parser
    def test_parser_forms(self):
        text = ("module\n\n/- import Fake -/ public import A.B -- import Z\nmeta import C\n"
                "import all D\nimport E public import F\n-- import G\n\ndef x := 1\nimport H\n")
        self.assertEqual([m for _, m in C.parse_imports(text)], ["A.B", "C", "D", "E", "F"])

    def test_parser_split_and_exotic_forms(self):
        def mods(text):
            return [(n, m) for n, m in C.parse_imports(text)]
        self.assertEqual(mods("module\n\npublic import\n  Lake\n"), [(4, "Lake")])
        self.assertEqual(mods("module\nimport\n\n  A.B\nimport all\n C\n"), [(4, "A.B"), (6, "C")])
        self.assertEqual(mods("module\npublic meta import X\npublic import all Y\nmeta import Z\n"),
                         [(2, "X"), (3, "Y"), (4, "Z")])
        # Lean: `meta public import` is not an import; one module per `import`; `;` / stray token end the header
        self.assertEqual(mods("module\nmeta public import X\n"), [])
        self.assertEqual(mods("module\nimport A B\nimport C\n"), [(2, "A")])
        self.assertEqual(mods("module\nimport A;\nimport C\n"), [(2, "A")])
        self.assertEqual(mods("module\nimport A . B\n"), [(2, "A")])
        self.assertEqual(mods("module\nimport A\nopen X\nimport C\n"), [(2, "A")])
        self.assertEqual(mods("module\nprelude\nimport A\n"), [(3, "A")])
        self.assertEqual(mods("prelude\nmodule\nimport A\n"), [])
        self.assertEqual(mods("module\n/- c -/ import /- d -/ A -- e\n"), [(2, "A")])
        self.assertEqual(C.parse_import_modules("module\nimport Fx.«P.Q»\n"), [(2, ("Fx", "P.Q"))])

    def test_unlintable_header_fails_closed(self):
        root = self.make({"Proj/A.lean": "module\n/- never closed\nimport Proj.B\n"})
        self.assertEqual(self.errs(root), ["Proj/A.lean:0:unlintable:unterminated-block-comment"])

    def test_guillemet_import_cannot_hide(self):
        root = self.make({"Proj/A.lean": "module\nimport «q\"»\nimport Rogue.X\n"})
        # `«q"»` is a (disallowed) module name, and masking does not swallow what follows
        e = self.errs(root)
        self.assertIn("Proj/A.lean:2:disallowed-import:q\"", e)

    def test_split_import_is_disallowed(self):
        root = self.make({"Proj/A.lean": "module\n\npublic import\n  Lake\n"})
        self.assertEqual(self.errs(root), ["Proj/A.lean:4:forbidden-meta-import:Lake"])

    def test_parser_guillemets_and_string(self):
        text = 'module\nimport «Foo».Bar\n/-! doc import X -/\nnamespace N\n'
        self.assertEqual([m for _, m in C.parse_imports(text)], ["Foo.Bar"])

    # allow-list
    def test_clean_with_external_and_core(self):
        root = self.make({"Proj/A.lean": "module\nimport Mathlib.Foo\nimport Std.Data\nimport Init\nimport Proj.B\n",
                          "Proj/B.lean": "module\n", "Proj.lean": "module\npublic import Proj.A\n"})
        self.assertEqual(self.errs(root), [])

    def test_bare_umbrellas_are_forbidden_even_when_the_dependency_exists(self):
        for umbrella in ("Mathlib", "IsotropicVariance"):
            root = self.make({"Proj/A.lean": f"module\npublic import «{umbrella}»\n"})
            self.assertEqual(self.errs(root), [f"Proj/A.lean:2:disallowed-import:{umbrella}"])

    def test_lean_and_qq_imports_forbidden(self):
        for imp in ("import Lean", "public import Lean.Elab.Command", "meta import Lean.Meta", "import all Lean.Data.Json",
                    "import Qq", "import Qq.Macro", "import Lake", "public import Lake.DSL"):
            root = self.make({"Proj/A.lean": f"module\n{imp}\n"})
            e = self.errs(root)
            self.assertEqual(len(e), 1, imp)
            self.assertIn(":2:forbidden-meta-import:", e[0], imp)

    def test_other_libraries_of_the_dependencies_are_forbidden(self):
        # FPPVariance's other libraries and Mathlib's transitive packages are not importable directly
        for imp in ("Audit.Foo", "Batteries.Data.List.Basic", "Aesop.Foo"):
            root = self.make({"Proj/A.lean": f"module\nimport {imp}\n"})
            self.assertEqual(self.errs(root), [f"Proj/A.lean:2:disallowed-import:{imp}"], imp)

    def test_fpp_dependencies_forbidden_even_when_present(self):
        for bad in ("CurvatureVariance.Foo", "CurvatureVariance", "IsotropicVariance.X",
                    "AhlbergHoffman.Strict.Foo", "AhlbergHoffman", "AhlbergHoffmanTools.X",
                    "AhlbergHoffmanAudit.X"):
            root = self.make({"Proj/A.lean": f"module\nimport {bad}\n"})
            self.assertEqual(self.errs(root), [f"Proj/A.lean:2:disallowed-import:{bad}"], bad)

    def test_unknown_root_forbidden_all_forms(self):
        for form in ("import Rogue.X", "public import Rogue.X", "meta import Rogue.X", "import all Rogue.X"):
            root = self.make({"Proj/A.lean": f"module\n{form}\n"})
            self.assertEqual(self.errs(root), ["Proj/A.lean:2:disallowed-import:Rogue.X"], form)

    def test_bad_import_hidden_in_comment_not_flagged(self):
        root = self.make({"Proj/A.lean": "module\n-- import Rogue.X\n/- import Rogue.Y -/\n"})
        self.assertEqual(self.errs(root), [])

    def test_unresolved_project_import(self):
        root = self.make({"Proj/A.lean": "module\nimport Proj.Missing\n"})
        self.assertEqual(self.errs(root), ["Proj/A.lean:2:unresolved-project-import:Proj.Missing"])

    def test_new_lib_is_covered_and_transitive(self):
        lake = LAKEFILE + "\nlean_lib «Extra» where\n  globs := #[.andSubmodules `Extra]\n"
        root = self.make({"Proj/A.lean": "module\nimport Extra.B\n",
                          "Extra/B.lean": "module\nimport Extra.C\n",
                          "Extra/C.lean": "module\nimport Audit.Z\n"})
        (root / "lakefile.lean").write_text(lake)
        self.assertEqual(self.errs(root), ["Extra/C.lean:2:disallowed-import:Audit.Z"])

    def test_transitive_through_excluded_dir_still_walked(self):
        # an excluded-directory file reached via an import is still walked.
        lake = LAKEFILE.replace("`Proj]", "`Proj]")
        root = self.make({"Proj/A.lean": "module\nimport Proj.source.S\n",
                          "Proj/source/S.lean": "module\nimport Rogue.Q\n"})
        self.assertIn("Proj/source/S.lean:2:disallowed-import:Rogue.Q", self.errs(root))

    def test_environment_not_resolved(self):
        root = self.make({"Proj/A.lean": "module\n"}, pkgs={"mathlib": PKGS["mathlib"]})
        with self.assertRaises(C.EnvironmentError_) as cm:
            self.errs(root)
        self.assertIn("environment not resolved", str(cm.exception))
        self.assertIn("FPPVariance", str(cm.exception))
        with contextlib.redirect_stdout(io.StringIO()) as out:
            self.assertEqual(C.main(["--root", str(root)]), 1)
        self.assertIn("environment not resolved", out.getvalue())

    def test_cli_ok(self):
        root = self.make({"Proj/A.lean": "module\n"})
        from unittest import mock
        real = C.check
        with mock.patch.object(C, "check", lambda r, m: real(r, m, deps_runner=None)):
            with contextlib.redirect_stdout(io.StringIO()) as out:
                self.assertEqual(C.main(["--root", str(root)]), 0)
        self.assertEqual(out.getvalue().strip(), "GUARD_OK check_imports")

    # lean --deps cross-validation (fake runner)
    def fake_runner(self, mapping, dirs=()):
        def run(files, root):
            return list(dirs), {m: mapping.get(m, []) for m in files}
        return run

    def test_deps_agreement_and_disagreement(self):
        root = self.make({"Proj/A.lean": "module\nimport Std.Foo\n"})
        lib = root / "lib"
        (lib / "Std").mkdir(parents=True)
        (lib / "Std" / "Foo.olean").touch()
        (lib / "Std" / "Bar.olean").touch()
        good = {("Proj", "A"): [str(lib / "Std/Foo.olean"), str(lib / "Init.olean")]}
        self.assertEqual(self.errs(root, self.fake_runner(good, [str(lib)])), [])
        extra = {("Proj", "A"): [str(lib / "Std/Foo.olean"), str(lib / "Std/Bar.olean")]}
        e = self.errs(root, self.fake_runner(extra, [str(lib)]))
        self.assertTrue(len(e) == 1 and "deps-disagreement" in e[0] and "lean-only" in e[0], e)
        missing = {("Proj", "A"): []}
        e = self.errs(root, self.fake_runner(missing, [str(lib)]))
        self.assertTrue(len(e) == 1 and "parser-only" in e[0], e)
        failed = lambda files, r: ([], {m: "boom" for m in files})  # noqa: E731
        self.assertEqual(self.errs(root, failed), ["Proj/A.lean:0:deps-failed:boom"])

    # real `lean --deps`
    def real_runner(self):
        lean = shutil.which("lean")
        if not lean:
            self.skipTest("lean not found")
        import os
        return C.LeanDepsRunner(dict(os.environ, LEAN_PATH=""), [], lean_bin=lean)

    def test_real_lean_deps_agrees_on_exotic_headers(self):
        files = {
            "Proj/A.lean": "module\n\npublic import\n  Std.Data.HashMap\npublic meta import Std.Data.HashSet\n"
                           "import all Std.Data.DHashMap\n/- c -/ import /- d -/ Proj.B -- e\nimport Std.Data.HashMap.Basic"
                           " Std.Data.HashSet.Basic\nimport Std.Data.HashMap.Lemmas\n\ndef x := 1\n",
            "Proj/B.lean": "module\nmeta public import Std.Data.HashMap\nimport Proj.C;\nimport Std.Data.HashSet\n",
            "Proj/C.lean": "prelude\nimport Std.Data.HashMap\n",
            "Proj.lean": "module\npublic import Proj.A\n",
        }
        root = self.make(files)
        self.assertEqual(self.errs(root, self.real_runner()), [])

    def test_real_lean_deps_flags_parser_mismatch(self):
        # a header the parser reads differently from Lean must fail (here: a deliberately wrong parser)
        root = self.make({"Proj/A.lean": "module\nimport Std.Data.HashMap\nimport Std.Data.HashSet\n"})
        original = C.parse_import_modules
        C.parse_import_modules = lambda text: original(text)[:1]
        try:
            e = self.errs(root, self.real_runner())
        finally:
            C.parse_import_modules = original
        self.assertTrue(any("deps-disagreement" in x and "lean-only" in x for x in e), e)

    def test_real_lean_deps_failure_is_failure(self):
        root = self.make({"Proj/A.lean": "module\nimport Lean.Data.NoSuchModule\n"})
        e = self.errs(root, self.real_runner())
        self.assertTrue(any("deps-" in x for x in e), e)

    # quarantine
    def manifest(self, root_files):
        t = Tree()
        t.addCleanup = self.addCleanup
        rel, text, manifest = t.draft()
        return rel, text, manifest

    def test_draft_quarantine(self):
        rel, text, manifest = self.manifest(None)
        base = {rel: text, "Proj/Impl.lean": "module\n"}
        self.assertEqual(self.errs(self.make(base, manifest)), [])
        # importing the anchor from an ordinary module
        bad = dict(base, **{"Proj/Use.lean": "module\nimport Proj.Frozen.T\n"})
        e = self.errs(self.make(bad, manifest))
        self.assertIn("Proj/Use.lean:0:imports-draft-anchor:Proj.Frozen.T", e)
        # importing the provider
        bad = dict(base, **{"Proj/Use.lean": "module\nimport Proj.Impl\n"})
        self.assertEqual(self.errs(self.make(bad, manifest)), ["Proj/Use.lean:0:imports-draft-provider:Proj.Impl"])
        # transitive importer
        bad = dict(base, **{"Proj/Use.lean": "module\nimport Proj.Mid\n", "Proj/Mid.lean": "module\nimport Proj.Impl\n"})
        e = self.errs(self.make(bad, manifest))
        self.assertTrue(any("Proj/Use.lean" in x for x in e) and any("Proj/Mid.lean" in x for x in e), e)

    def test_sealed_anchor_not_quarantined(self):
        rel, text, manifest = self.manifest(None)
        manifest["anchors"][0]["state"] = "SEALED"
        bad = {rel: text, "Proj/Impl.lean": "module\n", "Proj/Use.lean": "module\nimport Proj.Frozen.T\n"}
        self.assertEqual(self.errs(self.make(bad, manifest)), [])

    def test_malformed_manifest_fails_closed(self):
        root = self.make({"Proj/A.lean": "module\n"}, {"anchors": [{"kind": "theorem", "state": "DRAFT_SORRY"}]})
        self.assertEqual(self.errs(root), ["frozen-anchors.json:anchor[0]:malformed-draft-anchor"])
        root = self.make({"Proj/A.lean": "module\n"})
        (root / "frozen-anchors.json").write_text("nope")
        self.assertTrue(self.errs(root))


if __name__ == "__main__":
    unittest.main()
