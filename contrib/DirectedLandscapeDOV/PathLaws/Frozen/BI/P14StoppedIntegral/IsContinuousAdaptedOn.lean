module

public import Mathlib.Probability.Process.Filtration
public import Mathlib.Topology.Instances.Real.Lemmas

@[expose] public section

namespace PathLaws

open MeasureTheory Set
open scoped NNReal ENNReal

def IsContinuousAdaptedOn
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (T : ℝ≥0) (P : Measure Ω)
    (H : ℝ≥0 → Ω → ℝ) : Prop :=
  (∀ u : Set.Iic T, Measurable[ℱ u.1] (H u.1)) ∧
    (∀ᵐ ω ∂P, Continuous (fun u : Set.Iic T => H u.1 ω))

end PathLaws

end
