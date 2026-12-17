module

public import PathLaws.Frozen.BI.P7OccupationExponential.OccupationTimeMeasure
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

@[expose] public section

open MeasureTheory Set

open scoped NNReal ENNReal

namespace PathLaws

noncomputable def potentialOccupation {E : Type*} {T : ℝ≥0}
    (V : E → ℝ≥0) (X : Iic T → E) : ℝ≥0∞ :=
  ∫⁻ u, (V (X u) : ℝ≥0∞) ∂occupationTimeMeasure T

end PathLaws

end
