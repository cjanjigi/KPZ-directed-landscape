module

public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.Instances.Real.Lemmas

@[expose] public section

open Set
open scoped Topology

namespace PathLaws.WholeLine

def finiteSpatialEval {E : Type*} [TopologicalSpace E]
    (A : Finset ℝ) (f : C(ℝ, E)) : A → E :=
  fun x => f x.1

end PathLaws.WholeLine

end
