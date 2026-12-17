module

public import PathLaws.Frozen.BI.P12L2Integral.ExistsUniqueBrownianIntegralL2

@[expose] public section

namespace PathLaws

open MeasureTheory Set
open scoped NNReal ENNReal

noncomputable def brownianIntegralL2
    {Ω ι : Type*} {mΩ : MeasurableSpace Ω} [Fintype ι] [DecidableEq ι]
    {ℱ : Filtration ℝ≥0 mΩ} {T : ℝ≥0} {P : Measure Ω}
    {a : Matrix ι ι ℝ} {B : Set.Iic T → Ω → EuclideanSpace ℝ ι}
    (hB : IsBrownianVectorOn ℱ a T B P) (i : ι) (u : Set.Iic T) :
    (elementaryIntegralDomain ℱ T P) →L[ℝ] Lp ℝ 2 P :=
  Classical.choose (existsUnique_brownianIntegralL2 hB i u).exists

end PathLaws

end
