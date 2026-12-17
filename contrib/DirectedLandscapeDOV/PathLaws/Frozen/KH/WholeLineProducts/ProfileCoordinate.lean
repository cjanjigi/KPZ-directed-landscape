module

public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.Instances.Real.Lemmas

@[expose] public section

open Set
open scoped Topology

namespace PathLaws.WholeLine

def profileCoordinate {ι : Type*} (i : ι) (f : C(ℝ, ι → ℝ)) : C(ℝ, ℝ) :=
  (ContinuousMap.eval i).comp f

end PathLaws.WholeLine

end
