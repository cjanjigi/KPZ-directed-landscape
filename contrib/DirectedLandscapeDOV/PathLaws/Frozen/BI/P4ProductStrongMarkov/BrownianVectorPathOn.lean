module

public import Mathlib.Topology.ContinuousMap.Basic
public import Mathlib.Topology.Instances.NNReal.Lemmas

@[expose] public section

open scoped NNReal

namespace PathLaws

def brownianVectorPathOn {ι : Type*} (L : ℝ≥0) (w : ι → C(ℝ≥0, ℝ)) :
    ι → C(Set.Iic L, ℝ) :=
  fun i => (w i).restrict (Set.Iic L)

end PathLaws

end
