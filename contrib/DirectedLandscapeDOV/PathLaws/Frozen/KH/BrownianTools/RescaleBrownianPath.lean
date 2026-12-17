module

public import Mathlib.Topology.ContinuousMap.Algebra
public import Mathlib.Topology.Instances.Real.Lemmas

@[expose] public section

open Set
universe u v

namespace PathLaws

noncomputable def rescaleBrownianPath (a c : ℝ) (w : C(ℝ, ℝ)) : C(ℝ, ℝ) where
  toFun x := c * w (a * x)
  continuous_toFun := continuous_const.mul
    (w.continuous.comp (continuous_const.mul continuous_id))

end PathLaws

end
