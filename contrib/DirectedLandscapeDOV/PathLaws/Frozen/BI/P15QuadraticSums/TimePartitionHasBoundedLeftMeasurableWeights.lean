module

public import PathLaws.Frozen.BI.P15QuadraticSums.TimePartition
public import Mathlib.Probability.Process.Filtration

@[expose] public section

namespace PathLaws

open MeasureTheory Set
open scoped NNReal ENNReal

def TimePartition.HasBoundedLeftMeasurableWeights
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {T : ℝ≥0} (p : TimePartition T)
    (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω)
    (H : Set.Iic T → Ω → ℝ) (C : ℝ) : Prop :=
  (∀ k : Fin p.count, Measurable[ℱ (p.point k.castSucc).1]
    (H (p.point k.castSucc))) ∧
  (∀ k : Fin p.count, ∀ᵐ ω ∂P, |H (p.point k.castSucc) ω| ≤ C)

end PathLaws

end
