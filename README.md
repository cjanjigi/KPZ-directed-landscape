# KPZ-directed-landscape

Lean 4 / Mathlib libraries for the directed landscape and the KPZ fixed point: the probability theory on spaces of
continuous fields, Brownian motion, the Airy kernel and the Tracy–Widom GUE law, Fredholm determinants, the
finite-particle TASEP formulas and their limit to the KPZ fixed point, together with the definitions of the
directed-landscape law that the formalization of planar first-passage percolation uses.

The libraries are written for the KPZ part of [FPP-fluctuations](https://github.com/scottnarmstrong/FPP-fluctuations)
(the paper `landscape.tex`, "From planar first-passage percolation to the directed landscape"). The theorems of that
paper are formalized there; this repository holds the published results it needs, so that they can be used independently.

## Contents

| Library | Contents | Files | Lines |
| --- | --- | ---: | ---: |
| `FieldProbability` | Borel structure, laws and tightness on spaces of continuous fields; finite-dimensional distributions and dense evaluations | 35 | 3,247 |
| `Brownian` | continuous Brownian law, two-sided Wiener measures with drift, bridges, hitting of linear boundaries, finite Gaussian grids | 45 | 7,496 |
| `Fredholm` | Fredholm determinants, Andréief's identity, determinant bounds and series | 19 | 1,430 |
| `Airy` | the Airy function and kernel, the Tracy–Widom GUE distribution function | 43 | 4,099 |
| `TASEP` | finite-particle TASEP and the one-sided fixed-point formula | 238 | 15,010 |
| `KPZFixedPoint` | the limit from TASEP to the KPZ fixed point | 35 | 4,084 |
| `Defs` | the field space, the predicate `IsDLLaw` and the MQR Fredholm distribution function | 3 | 356 |

Status (2026-12-14): every file is sorry-free and depends only on the axioms `propext`, `Classical.choice` and
`Quot.sound`. `FieldProbability`, `Brownian` and `Fredholm` are complete; `Airy`, `TASEP` and `KPZFixedPoint` are in
progress, and the definitions in `Defs` are to be frozen.

## Building

The toolchain is `leanprover/lean4:v4.35.0-rc2` and Mathlib is pinned in `lean/lakefile.lean`. From `lean/`:
`lake exe cache get` and then `lake build KPZDirectedLandscape`.

## Dauvergne–Ortmann–Virág formalization

The standalone [DirectedLandscapeDOV package](contrib/DirectedLandscapeDOV/README.md) formalizes
Airy sheet existence, uniqueness and coupling, Airy sheet metric composition, and directed landscape
existence and uniqueness. Build it from `contrib/DirectedLandscapeDOV/`.

## How the code was written

The Lean code was written by AI agents (OpenAI Codex GPT-6.2 Sol as prover, Anthropic Claude Opus as orchestrator and
auditor) under the direction of Scott Armstrong. The libraries were first developed in FPP-fluctuations (branch
`landscape`, commit `79349391`) and moved here by a mechanical rename, checked by reversing the renames byte for byte.

## Credit

Some statements, names and proof routes follow [cjanjigi/KPZ](https://github.com/cjanjigi/KPZ) by Chris Janjigian
(commit `83ea996`). Each file whose code is adapted from it carries the header
`-- Adapted from cjanjigi/KPZ (Chris Janjigian), <path> at commit 83ea996.`, and the statement shapes and names that
follow it are: the dense-evaluation and law-extension lemmas, the box coverings and the restriction bounds of
`FieldProbability`; the statement of Andréief's identity in `Fredholm`; the projective-limit theorem
`existsUnique_projective_limit_probability_measure` and the chaining file names; the Brownian natural filtration, the
strong Markov statement, the two-sided Brownian bridge characterization, the theorem `existsUnique_isBrownianReal_eval`
and the linear-boundary hitting bound in `Brownian`.

## Notes

Docstrings that cite line numbers of `landscape.tex` refer to the manuscript whose KPZ part FPP-fluctuations formalizes;
it will be published in that repository with the formalization.

## License

Apache-2.0 (see `LICENSE`).

## Author

Scott Armstrong, CNRS and Laboratoire Jacques-Louis Lions, Sorbonne Université; Courant Institute School of
Mathematics, Computing, and Data Science, New York University.

This work was supported by the European Research Council (ERC) under the European Union's Horizon Europe research and
innovation programme, grant agreement No. 101200828.
