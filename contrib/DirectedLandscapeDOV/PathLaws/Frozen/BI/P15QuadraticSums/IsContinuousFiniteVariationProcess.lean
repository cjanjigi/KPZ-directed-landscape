module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Topology.EMetricSpace.BoundedVariation
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

@[expose] public section

namespace PathLaws

open MeasureTheory Set
open scoped NNReal ENNReal

def IsContinuousFiniteVariationProcess
    {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] {T : ℝ≥0}
    (A : Set.Iic T → Ω → EuclideanSpace ℝ ι) (P : Measure Ω) : Prop :=
  (∀ u, Measurable (A u)) ∧
  (∀ᵐ ω ∂P, Continuous (fun u => A u ω)) ∧
  (∀ᵐ ω ∂P, BoundedVariationOn (fun u => A u ω) Set.univ)

end PathLaws

end
