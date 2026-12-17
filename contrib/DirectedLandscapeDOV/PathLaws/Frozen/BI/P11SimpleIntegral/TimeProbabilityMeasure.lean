module

public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

@[expose] public section

namespace PathLaws

open MeasureTheory Set
open scoped NNReal ENNReal

noncomputable def timeProbabilityMeasure
    {Ω : Type*} {mΩ : MeasurableSpace Ω} (T : ℝ≥0) (P : Measure Ω) :
    Measure (ℝ≥0 × Ω) :=
  (Measure.map Real.toNNReal
    (volume.restrict (Set.Icc (0 : ℝ) (T : ℝ)))).prod P

end PathLaws

end
