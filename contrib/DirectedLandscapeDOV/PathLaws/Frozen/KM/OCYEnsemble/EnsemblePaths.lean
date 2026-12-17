module

public import Mathlib
public import PathLaws.Frozen.KM.OCYEnsemble.PositiveTime

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ContDiff

namespace PathLaws.Polymer.OCY

abbrev EnsemblePaths (N : ℕ) := Fin (N + 1) → C(PositiveTime, ℝ)

end PathLaws.Polymer.OCY

end
