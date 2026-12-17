module

public import Mathlib.Topology.ContinuousMap.Basic
public import Mathlib.Topology.Instances.NNReal.Lemmas

@[expose] public section

namespace PathLaws

open Set
open scoped NNReal

def prefixPath {T a : ℝ≥0} (ha : a ≤ T)
    (X : C(Set.Icc (0 : ℝ) (T : ℝ), ℝ)) : C(Set.Icc (0 : ℝ) (a : ℝ), ℝ) :=
  ⟨fun u => X ⟨u.1, u.2.1,
      u.2.2.trans (show (a : ℝ) ≤ (T : ℝ) from ha)⟩,
    by fun_prop⟩

end PathLaws

end
