module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

@[expose] public section

open MeasureTheory Set

open scoped NNReal

namespace PathLaws

noncomputable def occupationTimeMeasure (T : ℝ≥0) : Measure (Iic T) :=
  (volume : Measure ℝ).comap (fun u : Iic T => (u.1 : ℝ))

end PathLaws

end
