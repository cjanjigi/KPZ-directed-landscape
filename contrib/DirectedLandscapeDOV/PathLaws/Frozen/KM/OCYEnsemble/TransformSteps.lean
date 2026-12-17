module

public import Mathlib
public import PathLaws.Frozen.KM.OCYEnsemble.EnsemblePaths
public import PathLaws.Frozen.KM.OCYEnsemble.ElementaryTransform

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ContDiff

namespace PathLaws.Polymer.OCY

def transform_steps (N : ℕ) :
    List (Fin N) → EnsemblePaths N → EnsemblePaths N → Prop
  | [], η, ξ => ξ = η
  | i :: word, η, ξ => ∃ ζ, elementary_transform N i η ζ ∧ transform_steps N word ζ ξ

end PathLaws.Polymer.OCY

end
