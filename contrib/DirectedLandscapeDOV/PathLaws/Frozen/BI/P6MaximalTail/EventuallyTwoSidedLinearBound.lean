module

public import Mathlib.Topology.ContinuousMap.Basic
public import Mathlib.Topology.Instances.NNReal.Lemmas

@[expose] public section

open scoped NNReal

namespace PathLaws

def EventuallyTwoSidedLinearBound
    {ι : Type*} (w : ι → C(ℝ, ℝ)) (a : ℝ) : Prop :=
  ∃ R : ℝ≥0, ∀ i, ∀ y : ℝ,
    (R : ℝ) ≤ |y| → |w i y| ≤ a * |y|

end PathLaws

end
