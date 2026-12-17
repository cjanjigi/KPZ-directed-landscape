module

public import Mathlib.Topology.ContinuousMap.Algebra
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Instances.NNReal.Lemmas

@[expose] public section

open Set NNReal
universe u v

namespace PathLaws

noncomputable def glueBrownianHalves (p n : C(ℝ≥0, ℝ)) : C(ℝ, ℝ) where
  toFun x := p (Real.toNNReal x) - p 0 + n (Real.toNNReal (-x)) - n 0
  continuous_toFun := by fun_prop

end PathLaws

end
