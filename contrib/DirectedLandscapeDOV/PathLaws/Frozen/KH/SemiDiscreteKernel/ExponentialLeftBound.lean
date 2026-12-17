module

public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Analysis.SpecialFunctions.Exp

@[expose] public section

open Set

namespace PathLaws.Polymer.SemiDiscrete

def exponential_left_bound (f : ℝ → ℝ) : Prop :=
  ∃ C a R : ℝ, 0 < C ∧ 0 < a ∧ ∀ x ≤ R, |f x| ≤ C * Real.exp (a * x)

end PathLaws.Polymer.SemiDiscrete

end
