module

public import KPZDirectedLandscape.TASEP.FCoeff.Defs
public import Mathlib.MeasureTheory.Integral.CircleIntegral
import KPZDirectedLandscape.TASEP.FCoeff.NegativeMode
import KPZDirectedLandscape.TASEP.FContour.LargeCircle2
import KPZDirectedLandscape.TASEP.FContour.Exponential
import KPZDirectedLandscape.TASEP.FContour.Exponential2
import KPZDirectedLandscape.TASEP.FContour.Contour

/-! Identification of the finite-difference modes and the Schütz large-circle formula. -/

public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators Classical ENNReal NNReal Topology

namespace KPZDirectedLandscape.TASEP

private theorem hasSum_schutz_nonpositive_row (t : ℝ) (d : ℤ) (k : ℕ) (j : Fin (k + 1)) :
    HasSum (fun m : ℕ => if ((k - j.val : ℕ) : ℤ) + (m : ℤ) - (d + k + 1) = -1 then
      (-1 : ℂ) ^ j.val * (k.choose j.val : ℂ) * (poissonCoeff t m : ℂ) else 0)
      ((-1 : ℂ) ^ j.val * (k.choose j.val : ℂ) * (poissonCoeff t (d + j.val) : ℂ)) := by
  have hj : j.val ≤ k := Nat.le_of_lt_succ j.isLt
  have hexp : ((k - j.val : ℕ) : ℤ) = (k : ℤ) - (j.val : ℤ) := Int.ofNat_sub hj
  rw [hexp]
  by_cases hd : 0 ≤ d + (j.val : ℤ)
  · let m₀ := (d + (j.val : ℤ)).toNat
    have hm₀ : (m₀ : ℤ) = d + (j.val : ℤ) := Int.toNat_of_nonneg hd
    rw [← hm₀]
    refine (hasSum_ite_eq m₀
      ((-1 : ℂ) ^ j.val * (k.choose j.val : ℂ) * (poissonCoeff t m₀ : ℂ))).congr_fun
      fun m => ?_
    have he : (k : ℤ) - j.val + (m : ℤ) - (d + k + 1) = -1 ↔ m = m₀ := by omega
    by_cases hm : m = m₀
    · rw [ite_eq_left (he.mpr hm), ite_eq_left hm, hm]
    · rw [ite_eq_right (he.not.mpr hm), ite_eq_right hm]
  · rw [poissonCoeff, ite_eq_right hd, Complex.ofReal_zero, mul_zero]
    refine hasSum_zero.congr_fun fun m => ?_
    rw [ite_eq_right (by omega)]

private theorem schutz_nonpositive_integrand (z : ℂ) (k : ℕ) :
    (-1 : ℂ) ^ (-(k : ℤ)) * (1 - z) ^ (-(-(k : ℤ))) = (z - 1) ^ k := by
  rw [neg_neg, zpow_neg, zpow_natCast, zpow_natCast, ← inv_pow, inv_neg, inv_one, ← mul_pow]
  congr 1
  ring

private theorem schutz_f_contour_neg_nat (k : ℕ) (t : ℝ≥0) (d : ℤ) (r : Set.Ioi (1 : ℝ)) :
    (schutzF (-(k : ℤ)) t d : ℂ) = (-1 : ℂ) ^ (-(k : ℤ)) *
      (∮ w in C(0, r.val), (1 - w) ^ (-(-(k : ℤ))) * Complex.exp ((t : ℝ) * (w - 1)) /
        w ^ (d - (-(k : ℤ)) + 1)) / (2 * Real.pi * Complex.I) := by
  have hr : 0 < r.val := lt_trans zero_lt_one r.property
  have hLaurent := hasSum_schutz_circle_product hr (d + k + 1)
    (fun j : Fin (k + 1) => (-1 : ℂ) ^ j.val * (k.choose j.val : ℂ))
    (fun m : ℕ => (poissonCoeff t m : ℂ))
    (fun j => ((k - j.val : ℕ) : ℤ)) (fun m => (m : ℤ))
    (fun z => (z - 1) ^ k) (fun z => Complex.exp ((t : ℝ) * (z - 1))) _
    (hasSum_fintype _).summable (summable_schutz_exponential_radius t.property)
    (fun z _ => hasSum_schutz_finite_binomial z k) (fun z _ => hasSum_schutz_exponential t z)
    (hasSum_schutz_nonpositive_row t d k)
  have hvalue : (schutzF (-(k : ℤ)) t d : ℂ) = ∑ j : Fin (k + 1),
      (-1 : ℂ) ^ j.val * (k.choose j.val : ℂ) * (poissonCoeff t (d + j.val) : ℂ) := by
    simp only [schutzF_neg_nat, ← Fin.sum_univ_eq_sum_range, Complex.ofReal_sum,
      Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_neg, Complex.ofReal_one,
      Complex.ofReal_natCast]
  rw [hvalue, (hasSum_fintype _).unique hLaurent, ← circleIntegral.integral_const_mul, sub_neg_eq_add]
  congr 1
  refine circleIntegral.integral_congr hr.le (fun z _ => ?_)
  rw [← schutz_nonpositive_integrand z k]
  ring

theorem schutz_f_contour (n : ℤ) (t : ℝ≥0) (d : ℤ) (r : Set.Ioi (1 : ℝ)) :
    (schutzF n t d : ℂ) = (-1 : ℂ) ^ n *
      (∮ w in C(0, r.val), (1 - w) ^ (-n) * Complex.exp ((t : ℝ) * (w - 1)) /
        w ^ (d - n + 1)) / (2 * Real.pi * Complex.I) := by
  by_cases hn : 0 < n
  · let k := n.toNat - 1
    have hk : (k : ℤ) + 1 = n := by omega
    simpa only [hk] using schutz_f_contour_positive k t d r
  · let k := (-n).toNat
    have hk : -(k : ℤ) = n := by omega
    simpa only [hk] using schutz_f_contour_neg_nat k t d r

end KPZDirectedLandscape.TASEP
