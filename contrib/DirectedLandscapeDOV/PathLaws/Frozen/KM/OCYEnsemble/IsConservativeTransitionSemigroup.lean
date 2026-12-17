module

public import Mathlib
public import PathLaws.Frozen.KM.OCYEnsemble.TodaState

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ContDiff

namespace PathLaws.Polymer.OCY

def is_conservative_transition_semigroup (N : ℕ)
    (K : ℝ≥0 → Kernel (TodaState N) (TodaState N)) : Prop :=
  (∀ t, IsMarkovKernel (K t)) ∧ K 0 = Kernel.id ∧
    ∀ u v, K (u + v) = Kernel.comp (K v) (K u)

end PathLaws.Polymer.OCY

end
