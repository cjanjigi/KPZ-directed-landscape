module

public import Mathlib
public import PathLaws.Frozen.KM.OCYEnsemble.PositiveTime

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ContDiff

namespace PathLaws.Polymer.OCY

abbrev PastPaths (N : ℕ) (t : PositiveTime) :=
  Fin (N + 1) → C({s : PositiveTime // s ≤ t}, ℝ)

end PathLaws.Polymer.OCY

end
