module

public import Mathlib

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ContDiff

namespace PathLaws.Polymer.OCY

abbrev TodaState (N : ℕ) := Fin (N + 1) → ℝ

end PathLaws.Polymer.OCY

end
