module

public import Mathlib

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ContDiff

namespace PathLaws.Polymer.OCY

abbrev TriangleCoordinates (N : ℕ) := (Σ k : Fin N, Fin (k.1 + 1)) → ℝ

end PathLaws.Polymer.OCY

end
