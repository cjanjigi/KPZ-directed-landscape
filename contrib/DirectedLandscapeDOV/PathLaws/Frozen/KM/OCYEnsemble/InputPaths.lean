module

public import Mathlib

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ContDiff

namespace PathLaws.Polymer.OCY

abbrev InputPaths (N : ℕ) := Fin (N + 1) → C(ℝ≥0, ℝ)

end PathLaws.Polymer.OCY

end
