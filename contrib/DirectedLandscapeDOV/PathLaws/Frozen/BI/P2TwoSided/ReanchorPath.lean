module

public import Mathlib.Topology.ContinuousMap.Algebra
public import Mathlib.Topology.Instances.Real.Lemmas

@[expose] public section

namespace PathLaws

def reanchorPath (a : ℝ) (w : C(ℝ, ℝ)) : C(ℝ, ℝ) where
  toFun x := w (x + a) - w a
  continuous_toFun :=
    (w.continuous.comp (continuous_id.add continuous_const)).sub
      continuous_const

end PathLaws

end
