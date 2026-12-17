module

public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.Order.Compact
public import Mathlib.Basic.NNReal.Basic

@[expose] public section

open Set

open scoped NNReal

namespace PathLaws

noncomputable def pathAbsMax
    (T : ℝ≥0) (w : C(ℝ≥0, ℝ)) : ℝ :=
  ‖w.restrict (Icc 0 T)‖

end PathLaws

end
