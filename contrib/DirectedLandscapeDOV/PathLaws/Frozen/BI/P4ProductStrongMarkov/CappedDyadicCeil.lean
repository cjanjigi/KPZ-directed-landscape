module

public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Basic.NNReal.Basic

@[expose] public section

open scoped NNReal

namespace PathLaws

noncomputable def cappedDyadicCeil (T : ℝ≥0) (n : ℕ) (r : ℝ≥0) : ℝ≥0 :=
  min T ((⌈r * (2 : ℝ≥0) ^ n⌉₊ : ℝ≥0) / (2 : ℝ≥0) ^ n)

end PathLaws

end
