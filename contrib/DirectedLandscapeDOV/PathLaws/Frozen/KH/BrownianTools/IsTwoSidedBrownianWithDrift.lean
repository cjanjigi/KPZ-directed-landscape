module

public import PathLaws.Frozen.KH.BrownianTools.LinearDriftPath
public import PathLaws.Brownian.TwoSided

@[expose] public section

open MeasureTheory ProbabilityTheory Set
universe u v

namespace PathLaws

def is_two_sided_brownian_with_drift
    {Ω : Type u} [MeasurableSpace Ω]
    (B : Ω → C(ℝ, ℝ)) (P : Measure Ω) (d m : ℝ) : Prop :=
  0 < d ∧ IsTwoSidedBrownianReal
    (fun ω => (Real.sqrt d)⁻¹ • (B ω - linearDriftPath m)) P

end PathLaws

end
