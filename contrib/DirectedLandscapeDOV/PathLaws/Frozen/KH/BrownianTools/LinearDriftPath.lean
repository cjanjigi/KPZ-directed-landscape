module

public import Mathlib.Topology.ContinuousMap.Algebra
public import Mathlib.Topology.Instances.Real.Lemmas

@[expose] public section

open Set
universe u v

namespace PathLaws

noncomputable def linearDriftPath (m : ℝ) : C(ℝ, ℝ) where
  toFun x := m * x
  continuous_toFun := continuous_const.mul continuous_id

end PathLaws

end
