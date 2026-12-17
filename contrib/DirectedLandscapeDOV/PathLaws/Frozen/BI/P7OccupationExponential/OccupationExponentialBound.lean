module

public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.NNReal.Basic

@[expose] public section

open scoped NNReal

namespace PathLaws

noncomputable def occupationExponentialBound (T α : ℝ≥0) : ℝ :=
  (2 : ℝ) ^ ⌈(T : ℝ) * (1 + 4 * (α : ℝ) ^ 2) / Real.pi⌉₊

end PathLaws

end
