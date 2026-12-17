module

public import Mathlib
public import PathLaws.Frozen.KM.OCYEnsemble.PositiveTime
public import PathLaws.Frozen.KM.OCYEnsemble.OCYTransform
public import PathLaws.Frozen.KM.OCYEnsemble.BrownianInputLaw
public import PathLaws.Frozen.KM.OCYEnsemble.TodaState
public import PathLaws.Frozen.KM.OCYEnsemble.EnsemblePoint
public import PathLaws.Frozen.KM.OCYEnsemble.PastRestriction
public import PathLaws.Frozen.KM.OCYEnsemble.BrownianInputLawProbability

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ContDiff

namespace PathLaws.Polymer.OCY

def has_transition_kernels (N : ℕ) (T : OCYTransform N)
    (W : ProbabilityMeasure C(ℝ≥0, ℝ))
    (K : ℝ≥0 → Kernel (TodaState N) (TodaState N)) : Prop :=
  ∀ (s : PositiveTime) (t : ℝ≥0),
    ∀ᵐ w ∂brownianInputLaw N W,
      condDistrib
        (fun v => ensemblePoint N (T.1 v) ⟨s.1 + t, add_pos_of_pos_of_nonneg s.2 t.2⟩)
        (fun v => pastRestriction N s (T.1 v)) (brownianInputLaw N W)
        (pastRestriction N s (T.1 w)) = K t (ensemblePoint N (T.1 w) s)

end PathLaws.Polymer.OCY

end
