module

public import Mathlib
public import PathLaws.Frozen.KM.OCYEnsemble.PositiveTime
public import PathLaws.Frozen.KM.OCYEnsemble.EnsemblePaths
public import PathLaws.Frozen.KM.OCYEnsemble.TodaState

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ContDiff

namespace PathLaws.Polymer.OCY

def ensemblePoint (N : ℕ) (η : EnsemblePaths N) (t : PositiveTime) : TodaState N :=
  fun i => η i t

end PathLaws.Polymer.OCY

end
