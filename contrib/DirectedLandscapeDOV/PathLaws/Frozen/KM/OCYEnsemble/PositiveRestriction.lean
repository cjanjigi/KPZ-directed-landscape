module

public import Mathlib
public import PathLaws.Frozen.KM.OCYEnsemble.InputPaths
public import PathLaws.Frozen.KM.OCYEnsemble.EnsemblePaths

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ContDiff

namespace PathLaws.Polymer.OCY

def positiveRestriction (N : ℕ) (w : InputPaths N) : EnsemblePaths N :=
  fun i => ⟨fun t => w i ⟨t.1, t.2.le⟩, by fun_prop⟩

end PathLaws.Polymer.OCY

end
