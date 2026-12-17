module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic

@[expose] public section

open Set BigOperators

namespace PathLaws

noncomputable def productTest {ι : Type*} [Fintype ι]
    (f : ι → ℝ → ℝ) (x : ι → ℝ) : ℝ :=
  ∏ i, f i (x i)

end PathLaws

end
