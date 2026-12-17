import Lake
open Lake DSL

/-
Dauvergne–Ortmann–Virág, "The directed landscape" (arXiv:1812.00309): existence, uniqueness and
coupling of the Airy sheet, the metric composition law, and existence and uniqueness of the directed
landscape. A self-contained copy of the import closure of these three theorems from the KPZ Boundary
project, with module and declaration names unchanged. Same Lean toolchain and Mathlib commit as
KPZ-directed-landscape (v4.35.0-rc2; the Mathlib tag v4.35.0-rc2 is commit 065356127b1dc0016f66b7283ce0ce2c4055aa55).
-/
package «DirectedLandscapeDOV» where

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @ "v4.35.0-rc2"

/-- The three headline theorems and the axiom check. -/
@[default_target]
lean_lib «DirectedLandscapeDOV» where
  roots := #[`DirectedLandscapeDOV, `AxiomsCheck]
  leanOptions := #[
    ⟨`autoImplicit, false⟩,
    ⟨`relaxedAutoImplicit, false⟩,
    ⟨`linter.unusedVariables, true⟩,
    ⟨`linter.unusedSectionVars, true⟩,
    ⟨`linter.unusedSimpArgs, true⟩,
    ⟨`linter.unnecessarySimpa, true⟩,
    ⟨`linter.deprecated, true⟩
  ]

lean_lib «PathLaws» where
  globs := #[.andSubmodules `PathLaws]
  leanOptions := #[
    ⟨`autoImplicit, false⟩,
    ⟨`relaxedAutoImplicit, false⟩,
    ⟨`linter.unusedVariables, true⟩,
    ⟨`linter.unusedSectionVars, true⟩,
    ⟨`linter.unusedSimpArgs, true⟩,
    ⟨`linter.unnecessarySimpa, true⟩,
    ⟨`linter.deprecated, true⟩
  ]

lean_lib «GaussianAnalysis» where
  globs := #[.andSubmodules `GaussianAnalysis]
  leanOptions := #[
    ⟨`autoImplicit, false⟩,
    ⟨`relaxedAutoImplicit, false⟩,
    ⟨`linter.unusedVariables, true⟩,
    ⟨`linter.unusedSectionVars, true⟩,
    ⟨`linter.unusedSimpArgs, true⟩,
    ⟨`linter.unnecessarySimpa, true⟩,
    ⟨`linter.deprecated, true⟩
  ]

lean_lib «ErgodicTheory» where
  globs := #[.andSubmodules `ErgodicTheory]
  leanOptions := #[
    ⟨`autoImplicit, false⟩,
    ⟨`relaxedAutoImplicit, false⟩,
    ⟨`linter.unusedVariables, true⟩,
    ⟨`linter.unusedSectionVars, true⟩,
    ⟨`linter.unusedSimpArgs, true⟩,
    ⟨`linter.unnecessarySimpa, true⟩,
    ⟨`linter.deprecated, true⟩
  ]

lean_lib «RandomWalk» where
  globs := #[.andSubmodules `RandomWalk]
  leanOptions := #[
    ⟨`autoImplicit, false⟩,
    ⟨`relaxedAutoImplicit, false⟩,
    ⟨`linter.unusedVariables, true⟩,
    ⟨`linter.unusedSectionVars, true⟩,
    ⟨`linter.unusedSimpArgs, true⟩,
    ⟨`linter.unnecessarySimpa, true⟩,
    ⟨`linter.deprecated, true⟩
  ]

