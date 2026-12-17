module

public import PathLaws.Frozen.BI.P11SimpleIntegral.PredictableElementary
public import Mathlib.Analysis.InnerProductSpace.PiL2

@[expose] public section

namespace PathLaws

open MeasureTheory Set
open scoped NNReal ENNReal

noncomputable def PredictableElementary.brownianSum
    {Ω ι : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {T : ℝ≥0} {P : Measure Ω}
    (H : PredictableElementary ℱ T P)
    (B : Set.Iic T → Ω → EuclideanSpace ℝ ι)
    (i : ι) (u : Set.Iic T) (ω : Ω) : ℝ :=
  ∑ k, H.coeff k ω * (B (min (H.right k) u) ω i - B (min (H.left k) u) ω i)

end PathLaws

end
