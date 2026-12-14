module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Nat.Choose.Sum

/-! The inverse-binomial series and the finite binomial expansion on the large circle. -/

public section

open Set Filter
open scoped BigOperators Classical Topology

namespace KPZDirectedLandscape.TASEP

theorem hasSum_schutz_inverse_binomial {z : ℂ} (hz : 1 < ‖z‖) (k : ℕ) :
    HasSum (fun j : ℕ => (((j + k).choose k : ℕ) : ℂ) * z ^ (-(j : ℤ)))
      (1 / (1 - z⁻¹) ^ (k + 1)) := by
  have hi : ‖z⁻¹‖ < 1 := by
    rw [norm_inv]
    exact (inv_lt_one₀ (lt_trans zero_lt_one hz)).2 hz
  simpa only [zpow_neg, zpow_natCast, inv_pow] using
    (hasSum_choose_mul_geometric_of_norm_lt_one k hi)

theorem summable_schutz_inverse_binomial_radius {r : ℝ} (hr : 1 < r) (k : ℕ) :
    Summable (fun j : ℕ => ‖(((j + k).choose k : ℕ) : ℂ)‖ * r ^ (-(j : ℤ))) := by
  have hi : ‖r⁻¹‖ < 1 := by
    have hr0 := lt_trans zero_lt_one hr
    rw [Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hr0.le)]
    exact (inv_lt_one₀ hr0).2 hr
  simpa only [Complex.norm_natCast, zpow_neg, zpow_natCast, inv_pow] using
    (hasSum_choose_mul_geometric_of_norm_lt_one k hi).summable

theorem hasSum_schutz_finite_binomial (z : ℂ) (k : ℕ) :
    HasSum (fun j : Fin (k + 1) => (-1 : ℂ) ^ j.val * (k.choose j.val : ℂ) *
      z ^ ((k - j.val : ℕ) : ℤ)) ((z - 1) ^ k) := by
  rw [sub_eq_add_neg, add_comm z, add_pow, ← Fin.sum_univ_eq_sum_range]
  refine (hasSum_fintype _).congr_fun fun j => ?_
  rw [zpow_natCast, mul_right_comm]

end KPZDirectedLandscape.TASEP
