module

public import Mathlib
public import PathLaws.Frozen.KM.OCYEnsemble.InputPaths
public import PathLaws.Frozen.KM.OCYEnsemble.EnsemblePaths
public import PathLaws.Frozen.KM.OCYEnsemble.IsOcyTransform

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ContDiff

namespace PathLaws.Polymer.OCY

abbrev OCYTransform (N : ℕ) := {T : InputPaths N → EnsemblePaths N // is_ocy_transform N T}

end PathLaws.Polymer.OCY

end
