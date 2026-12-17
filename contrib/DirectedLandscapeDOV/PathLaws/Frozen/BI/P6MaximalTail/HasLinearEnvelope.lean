module

public import Mathlib.Topology.ContinuousMap.Basic
public import Mathlib.Topology.Instances.NNReal.Lemmas

@[expose] public section

open scoped NNReal

namespace PathLaws

def HasLinearEnvelope
    {ι : Type*} (w : ι → C(ℝ≥0, ℝ)) (a : ℝ) : Prop :=
  ∃ A : ℝ, 0 ≤ A ∧ ∀ i, ∀ u : ℝ≥0,
    |w i u| ≤ A + a * (u : ℝ)

end PathLaws

end
