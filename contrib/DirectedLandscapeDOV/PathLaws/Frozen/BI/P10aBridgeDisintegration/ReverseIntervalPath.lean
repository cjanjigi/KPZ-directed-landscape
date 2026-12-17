module

public import Mathlib.Topology.ContinuousMap.Basic
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Tactic.Linarith

@[expose] public section

namespace PathLaws

open Set
open scoped NNReal

def reverseIntervalPath (s t : ℝ)
    (X : C(↥(Set.Icc s t), ℝ)) :
    C(↥(Set.Icc s t), ℝ) :=
  ⟨fun u => X ⟨s + t - u.1, by
      constructor <;> linarith [u.2.1, u.2.2]⟩,
    by fun_prop⟩

end PathLaws

end
