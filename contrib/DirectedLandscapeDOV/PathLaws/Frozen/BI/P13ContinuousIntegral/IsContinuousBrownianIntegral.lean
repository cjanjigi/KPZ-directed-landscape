module

public import PathLaws.Frozen.BI.P12L2Integral.BrownianIntegralL2

@[expose] public section

namespace PathLaws

open MeasureTheory Set
open scoped NNReal ENNReal

def IsContinuousBrownianIntegral
    {Ω ι : Type*} {mΩ : MeasurableSpace Ω} [Fintype ι] [DecidableEq ι]
    {ℱ : Filtration ℝ≥0 mΩ} {T : ℝ≥0} {P : Measure Ω}
    {a : Matrix ι ι ℝ} {B : Set.Iic T → Ω → EuclideanSpace ℝ ι}
    (hB : IsBrownianVectorOn ℱ a T B P) (i : ι)
    (f : elementaryIntegralDomain ℱ T P) (I : Set.Iic T → Ω → ℝ) : Prop :=
  (∀ u : Set.Iic T, Measurable[ℱ u.1] (I u)) ∧
    (∀ᵐ ω ∂P, Continuous (fun u : Set.Iic T => I u ω)) ∧
    ∀ u : Set.Iic T,
      I u =ᵐ[P] (brownianIntegralL2 hB i u f : Ω → ℝ)

end PathLaws

end
