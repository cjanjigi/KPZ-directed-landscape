module

public import Mathlib.Topology.ContinuousMap.Basic
public import Mathlib.Topology.Instances.NNReal.Lemmas

@[expose] public section

open scoped NNReal

namespace PathLaws

def EventuallyLinearBound
    {ι : Type*} (w : ι → C(ℝ≥0, ℝ)) (a : ℝ) : Prop :=
  ∃ R : ℝ≥0, ∀ i, ∀ u : ℝ≥0,
    R ≤ u → |w i u| ≤ a * (u : ℝ)

end PathLaws

end
