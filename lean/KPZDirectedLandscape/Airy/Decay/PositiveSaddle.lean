module

public import KPZDirectedLandscape.Airy.Vertical.Ai
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import KPZDirectedLandscape.Airy.Decay.FixedLine

/-!
# Cubic Airy decay for nonnegative arguments

For arguments at least one, the positive saddle lies on a line whose Gaussian
prefactor is bounded by the unit-line prefactor. The fixed-line estimate covers
the compact interval from zero to one. The decay exponent is the one in
DLMF §9.7(iii), (9.7.15).
-/

public section

open Filter MeasureTheory Set
open scoped BigOperators ENNReal Topology

namespace KPZDirectedLandscape.Airy

private theorem airy_saddle_exponent {x : ℝ} (hx : 0 < x) :
    Real.sqrt x ^ 3 / 3 - Real.sqrt x * x = -(2 / 3) * x ^ (3 / 2 : ℝ) := by
  have hp : x ^ (3 / 2 : ℝ) = Real.sqrt x * x := by
    rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num,
      Real.rpow_add hx, Real.rpow_one, Real.sqrt_eq_rpow]
  rw [hp, pow_succ, Real.sq_sqrt hx.le]
  ring

/-- The positive saddle yields a uniform cubic exponential bound on the nonnegative axis. -/
theorem abs_airyAi_le_exp_rpow : ∃ C : ℝ, 0 < C ∧
    ∀ x : ℝ, 0 ≤ x → |airyAi x| ≤ C * Real.exp (-(2 / 3) * x ^ (3 / 2 : ℝ)) := by
  obtain ⟨C, hC, hFixed⟩ := abs_airyAi_le_exp
  refine ⟨max (Real.sqrt Real.pi / (2 * Real.pi)) (C * Real.exp (2 / 3)),
    lt_of_lt_of_le (mul_pos hC (Real.exp_pos _)) (le_max_right _ _), ?_⟩
  intro x hx
  by_cases hxOne : 1 ≤ x
  · have hxPos : 0 < x := lt_of_lt_of_le zero_lt_one hxOne
    have hSaddle :=
      abs_airyAi_le_gaussian_line ⟨Real.sqrt x, Real.sqrt_pos.2 hxPos⟩
        (Real.one_le_sqrt.mpr hxOne) x
    change |airyAi x| ≤ Real.sqrt Real.pi / (2 * Real.pi) *
      Real.exp (Real.sqrt x ^ 3 / 3 - Real.sqrt x * x) at hSaddle
    rw [airy_saddle_exponent hxPos] at hSaddle
    exact hSaddle.trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
  · have hp : x ^ (3 / 2 : ℝ) ≤ 1 := by
      simpa only [Real.one_rpow] using
        Real.rpow_le_rpow hx (le_of_not_ge hxOne) (by norm_num : 0 ≤ (3 / 2 : ℝ))
    have hExp : Real.exp (-(2 / 3 : ℝ)) ≤
        Real.exp (-(2 / 3) * x ^ (3 / 2 : ℝ)) := by
      apply Real.exp_le_exp.mpr
      linarith only [hp]
    calc
      |airyAi x| ≤ C * Real.exp (-x) := hFixed x
      _ ≤ C := by
        simpa only [Real.exp_zero, mul_one] using
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_nonpos.mpr hx)) hC.le
      _ = (C * Real.exp (2 / 3)) * Real.exp (-(2 / 3)) := by
        rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
      _ ≤ (C * Real.exp (2 / 3)) * Real.exp (-(2 / 3) * x ^ (3 / 2 : ℝ)) :=
        mul_le_mul_of_nonneg_left hExp (mul_pos hC (Real.exp_pos _)).le
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le

end KPZDirectedLandscape.Airy
