module

public import PathLaws.Frozen.BI.P11SimpleIntegral.PredictableElementary

@[expose] public section

namespace PathLaws

open MeasureTheory Set
open scoped NNReal ENNReal

noncomputable def PredictableElementary.process
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {T : ℝ≥0} {P : Measure Ω}
    (H : PredictableElementary ℱ T P) (u : ℝ≥0) (ω : Ω) : ℝ :=
  ∑ k, if (H.left k).1 < u ∧ u ≤ (H.right k).1 then H.coeff k ω else 0

end PathLaws

end
