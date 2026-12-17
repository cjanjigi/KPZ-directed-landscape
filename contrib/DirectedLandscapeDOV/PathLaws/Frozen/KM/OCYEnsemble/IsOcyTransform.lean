module

public import Mathlib
public import PathLaws.Frozen.KM.OCYEnsemble.InputPaths
public import PathLaws.Frozen.KM.OCYEnsemble.EnsemblePaths
public import PathLaws.Frozen.KM.OCYEnsemble.PositiveRestriction
public import PathLaws.Frozen.KM.OCYEnsemble.TransformWord
public import PathLaws.Frozen.KM.OCYEnsemble.TransformSteps

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ContDiff

namespace PathLaws.Polymer.OCY

def is_ocy_transform (N : ℕ) (T : InputPaths N → EnsemblePaths N) : Prop :=
  ∀ w, transform_steps N (transformWord N) (positiveRestriction N w) (T w)

end PathLaws.Polymer.OCY

end
