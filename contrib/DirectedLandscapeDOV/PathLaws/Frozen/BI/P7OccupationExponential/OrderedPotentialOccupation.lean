module

public import PathLaws.Frozen.BI.P7OccupationExponential.OccupationTimeMeasure
public import Mathlib.MeasureTheory.Integral.Pi

@[expose] public section

open MeasureTheory Set

open scoped NNReal ENNReal

namespace PathLaws

noncomputable def orderedPotentialOccupation {E : Type*} {T : ℝ≥0}
    (V : E → ℝ≥0) (X : Iic T → E) (n : ℕ) : ℝ≥0∞ :=
  ∫⁻ u in {u : Fin n → Iic T | StrictMono u},
    ∏ i, (V (X (u i)) : ℝ≥0∞)
      ∂Measure.pi (fun _ : Fin n => occupationTimeMeasure T)

end PathLaws

end
