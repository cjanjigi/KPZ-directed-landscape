# DirectedLandscapeDOV

A self-contained Lean 4 package proving the three headline results of Dauvergne, Ortmann and Virág,
*The directed landscape* (arXiv:1812.00309), with no `sorry` and only the standard axioms
`propext`, `Classical.choice` and `Quot.sound`.

| Theorem (namespace `PathLaws.DL.Draft`) | Paper label | File |
| --- | --- | --- |
| `airySheet_exists_unique_and_coupling`: the Airy sheet law exists and is unique; one coupling carries the sheet and all Brownian last-passage environments with asymptotically small errors | `T:intro-sheet`, `T:airy-sheet` | `PathLaws/Frozen/DL/Headline/AirySheetExistsUniqueAndCoupling.lean` |
| `airySheet_metricComposition`: independent Airy sheets of scales s and t compose by max-plus to a sheet of scale r with r³ = s³ + t³, and the maximum is attained | `E:stable-st` | `PathLaws/Frozen/DL/Headline/AirySheetMetricComposition.lean` |
| `directedLandscape_exists_unique`: the law of the directed landscape exists and is unique | `T:landscape-r4` | `PathLaws/Frozen/DL/Headline/DirectedLandscapeExistsUnique.lean` |

The statements and the definitions they use are in `PathLaws/Frozen/DL/`. Each frozen theorem's proof
is one line applying a provider in `PathLaws/Provider/DL/Headline/`.

The existence and uniqueness theorem uses `PathLaws.DL.Draft.IsDirectedLandscapeLaw`,
the DOV characterization by Airy sheet marginals, independence and metric composition.
Relating this law to the finite-wedge marginals in the host repository’s `IsDLLaw`
is a separate integration step.

## Build

Toolchain `leanprover/lean4:v4.35.0-rc2`, Mathlib tag `v4.35.0-rc2` (commit
`065356127b1dc0016f66b7283ce0ce2c4055aa55`), the same pins as KPZ-directed-landscape.

    lake exe cache get
    lake build DirectedLandscapeDOV

`lake build` also compiles `AxiomsCheck.lean`, which prints the axioms of the three theorems; each should be
`[propext, Classical.choice, Quot.sound]`.

## Contents

1461 Lean files, 293146 lines. This is the import closure of the three theorems, copied from the KPZ
Boundary project with module and declaration names unchanged, in four libraries: `PathLaws` (Brownian
motion, Gibbs resampling, last passage percolation, the Airy line ensemble, Airy sheet and directed landscape),
`GaussianAnalysis`, `ErgodicTheory` and `RandomWalk`. Comments citing `runs/...` and `campaigns/...`
refer to review records in the originating project.

Some files adapt work of Yuchen Liao (marked in their headers; Apache 2.0, `LICENSE` and
`docs/airy-line-uniqueness/UPSTREAM-APACHE-2.0.txt`) and of Scott Armstrong
(Apache 2.0, `docs/directed-landscape/ARMSTRONG-APACHE-2.0.txt`).

The definitions under `PathLaws/Frozen/KM/` are general O'Connell–Yor ensemble definitions that the
last-passage results use.
