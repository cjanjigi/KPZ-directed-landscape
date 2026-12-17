module

public import PathLaws.Frozen.KH.BrownianTools.BrownianGrowthExponent
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.ENNReal.Real

@[expose] public section

open Set ENNReal NNReal
universe u v

namespace PathLaws

noncomputable def polynomialBrownianEnvelope (θ : BrownianGrowthExponent) {n : ℕ}
    (w : Fin (n + 1) → C(ℝ, ℝ)) : ℝ≥0∞ :=
  1 + ⨆ i, ⨆ t : ℝ,
    ENNReal.ofReal (|w i t| / (1 + |t| ^ (θ : ℝ)))

end PathLaws

end
