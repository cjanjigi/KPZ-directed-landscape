module

public import Mathlib.Topology.ContinuousMap.Basic
public import Mathlib.Topology.Instances.NNReal.Lemmas
public import Mathlib.Data.Fintype.BigOperators

@[expose] public section

open Set

open scoped NNReal

namespace PathLaws

noncomputable def pathL1Max
    {ι : Type*} [Fintype ι]
    (T : ℝ≥0) (x : ι → ℝ)
    (w : ι → C(ℝ≥0, ℝ)) : ℝ :=
  sSup ((fun u : ℝ≥0 => ∑ i, |x i + w i u|) '' Icc 0 T)

end PathLaws

end
