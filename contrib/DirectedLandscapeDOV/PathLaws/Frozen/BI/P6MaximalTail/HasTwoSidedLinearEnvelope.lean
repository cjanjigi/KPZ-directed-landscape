module

public import Mathlib.Topology.ContinuousMap.Basic
public import Mathlib.Topology.Instances.NNReal.Lemmas

@[expose] public section

namespace PathLaws

def HasTwoSidedLinearEnvelope
    {ι : Type*} (w : ι → C(ℝ, ℝ)) (a : ℝ) : Prop :=
  ∃ A : ℝ, 0 ≤ A ∧ ∀ i, ∀ y : ℝ,
    |w i y| ≤ A + a * |y|

end PathLaws

end
