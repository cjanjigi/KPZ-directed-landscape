module

public import KPZDirectedLandscape.KPZFixedPoint.Recenter.Rightmost
import KPZDirectedLandscape.Fredholm.Core.Series
import KPZDirectedLandscape.KPZFixedPoint.UpperKernel.UnitTime
import KPZDirectedLandscape.KPZFixedPoint.UpperSeries.OrderBound
import Mathlib.Analysis.Normed.Group.InfiniteSum

/-! The exact zeroth Fredholm term leaves a tail whose positive orders all
retain one factor of the threshold exponential. -/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace KPZDirectedLandscape.KPZFixedPoint

open Fredholm

private theorem upperSeries_succ_majorant {m e : ℝ} (hm : 0 ≤ m)
    (he : 0 ≤ e) (he₁ : e ≤ 1) (n : ℕ) :
    hadamardMajorant (m * e) (n + 1) ≤ hadamardMajorant m (n + 1) * e := by
  have hp : e ^ (n + 1) ≤ e := by
    rw [pow_succ]
    calc
      e ^ n * e ≤ 1 * e := mul_le_mul_of_nonneg_right (pow_le_one₀ he he₁) he
      _ = e := one_mul e
  rw [hadamardMajorant, hadamardMajorant, mul_pow]
  calc
    _ ≤ Real.sqrt (((n + 1 : ℕ) : ℝ) ^ (n + 1)) * (m ^ (n + 1) * e) /
          ((n + 1).factorial : ℝ) := by
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hp (pow_nonneg hm _))
          (Real.sqrt_nonneg _)) (Nat.cast_nonneg _)
    _ = _ := by ring

/-- Uniform unit-time upper tail for finite wedges beneath the linear envelope. -/
theorem one_sub_mqrCdfOne_le_exp (L : ℝ) (hL : 0 ≤ L) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (h : FiniteWedge),
      (∀ y : h.sites, h.height y ≤ L * |(y : ℝ)|) →
      ∀ b : ℝ, 0 ≤ b →
        1 - mqrCdfOne h ⟨1, zero_lt_one⟩ 0 b ≤ C * Real.exp (-2 * b) := by
  obtain ⟨A, hA, hbound⟩ := norm_mqrExtendedKernel_one_le_exp L hL
  let m := A / 2
  have hm : 0 ≤ m := div_nonneg hA (by norm_num)
  let g (n : ℕ) := hadamardMajorant m (n + 1)
  have hg : Summable g := (summable_nat_add_iff 1).2 (summable_hadamardMajorant m hm)
  refine ⟨∑' n, g n, tsum_nonneg (fun n => ?_), ?_⟩
  · exact div_nonneg (mul_nonneg (Real.sqrt_nonneg _) (pow_nonneg hm _)) (Nat.cast_nonneg _)
  · intro h hh b hb
    let e := Real.exp (-2 * b)
    have he : 0 ≤ e := (Real.exp_pos _).le
    have he₁ : e ≤ 1 := Real.exp_le_one_iff.mpr (by linarith only [hb])
    let : SigmaFinite (fredholmMeasure (fun _ : Fin 1 => b)) :=
      sigmaFinite_fredholmMeasure (fun _ => b)
    obtain ⟨K, hCDF, hK⟩ := upperSeries_kernel_majorant h hA hb (hbound h hh)
    have hnorm := summable_norm_term K
    have htail : Summable (fun n : ℕ => ‖term K (n + 1)‖) :=
      (summable_nat_add_iff 1).2 hnorm
    rw [hCDF]
    change 1 - (∑' k, term K k) ≤ (∑' n, g n) * e
    have hzero : term K 0 = 1 := term_zero K
    rw [hnorm.of_norm.tsum_eq_zero_add, hzero]
    calc
      _ = -(∑' n : ℕ, term K (n + 1)) := by ring
      _ ≤ ‖∑' n : ℕ, term K (n + 1)‖ := neg_le_abs _
      _ ≤ ∑' n : ℕ, ‖term K (n + 1)‖ := norm_tsum_le_tsum_norm htail
      _ ≤ ∑' n : ℕ, g n * e := htail.tsum_le_tsum
        (fun n => (hK (n + 1)).trans (upperSeries_succ_majorant hm he he₁ n)) (hg.mul_right e)
      _ = _ := hg.tsum_mul_right e

end KPZDirectedLandscape.KPZFixedPoint
