module

public import KPZDirectedLandscape.TASEP.FCoeff.Defs
public import Mathlib.MeasureTheory.Integral.CircleIntegral
import KPZDirectedLandscape.TASEP.FCoeff.PositiveTail2
import KPZDirectedLandscape.TASEP.FContour.LargeCircle2
import KPZDirectedLandscape.TASEP.FContour.Exponential
import KPZDirectedLandscape.TASEP.FContour.Exponential2
import KPZDirectedLandscape.TASEP.Newton.Pascal

/-! Identification of the positive Schütz modes by the exterior binomial series. -/

public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators Classical ENNReal NNReal Topology

namespace KPZDirectedLandscape.TASEP

private theorem hasSum_schutz_positive_row (t : ℝ) (d : ℤ) (k m : ℕ) :
    HasSum (fun j : ℕ => if (m : ℤ) + (-(j : ℤ)) - (d + 1) = -1 then
      (poissonCoeff t m : ℂ) * ((j + k).choose k : ℂ) else 0)
      ((if d ≤ (m : ℤ) then
        poissonCoeff t m * polyChoose ((m : ℤ) - d + k) k else 0 : ℝ) : ℂ) := by
  by_cases hm : d ≤ (m : ℤ)
  · let j₀ := ((m : ℤ) - d).toNat
    have hj₀ : (j₀ : ℤ) = (m : ℤ) - d := Int.toNat_of_nonneg (sub_nonneg.mpr hm)
    have hcast : ((j₀ + k : ℕ) : ℤ) = (m : ℤ) - d + k := by
      rw [Nat.cast_add, hj₀]
    rw [ite_eq_left hm, ← hcast, polyChoose_natCast, Complex.ofReal_mul, Complex.ofReal_natCast]
    refine (hasSum_ite_eq j₀ ((poissonCoeff t m : ℂ) * ((j₀ + k).choose k : ℂ))).congr_fun
      fun j => ?_
    have he : (m : ℤ) + (-(j : ℤ)) - (d + 1) = -1 ↔ j = j₀ := by omega
    by_cases hj : j = j₀
    · rw [ite_eq_left (he.mpr hj), ite_eq_left hj, hj]
    · rw [ite_eq_right (he.not.mpr hj), ite_eq_right hj]
  · rw [ite_eq_right hm, Complex.ofReal_zero]
    refine hasSum_zero.congr_fun fun j => ?_
    rw [ite_eq_right (by omega)]

private theorem schutz_positive_integrand (z : ℂ) (hz : z ≠ 0) (k : ℕ) (d : ℤ) (E : ℂ) :
    (-1 : ℂ) ^ ((k : ℤ) + 1) *
        ((1 - z) ^ (-((k : ℤ) + 1)) * E / z ^ (d - ((k : ℤ) + 1) + 1)) =
      E * (1 / (1 - z⁻¹) ^ (k + 1)) / z ^ (d + 1) := by
  have hbase : 1 - z = (-1 : ℂ) * z * (1 - z⁻¹) := by
    rw [mul_sub, mul_one, mul_assoc (-1 : ℂ) z, mul_inv_cancel₀ hz]
    ring
  let n : ℤ := (k : ℤ) + 1
  change (-1 : ℂ) ^ n * ((1 - z) ^ (-n) * E / z ^ (d - n + 1)) = _
  have hn : n = ((k + 1 : ℕ) : ℤ) := by simp [n]
  have hsign : (-1 : ℂ) ^ n * (-1 : ℂ) ^ (-n) = 1 := by
    rw [← zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), add_neg_cancel, zpow_zero]
  have hpower : z ^ (-n) / z ^ (d - n + 1) = (z ^ (d + 1))⁻¹ := by
    rw [← zpow_sub₀ hz, show -n - (d - n + 1) = -(d + 1) by omega, zpow_neg]
  have hgeom : (1 - z⁻¹) ^ (-n) = 1 / (1 - z⁻¹) ^ (k + 1) := by
    rw [hn, zpow_neg, zpow_natCast, one_div]
  rw [hbase, (Commute.all _ _).mul_zpow, (Commute.all _ _).mul_zpow, hgeom]
  simp only [div_eq_mul_inv] at hpower ⊢
  calc
    _ = ((-1 : ℂ) ^ n * (-1 : ℂ) ^ (-n)) *
        (z ^ (-n) * (z ^ (d - n + 1))⁻¹) * (E * ((1 - z⁻¹) ^ (k + 1))⁻¹) := by ring
    _ = _ := by rw [hsign, hpower, one_mul]; ring

theorem schutz_f_contour_positive (k : ℕ) (t : ℝ≥0) (d : ℤ) (r : Set.Ioi (1 : ℝ)) :
    (schutzF ((k : ℤ) + 1) t d : ℂ) = (-1 : ℂ) ^ ((k : ℤ) + 1) *
      (∮ w in C(0, r.val), (1 - w) ^ (-((k : ℤ) + 1)) * Complex.exp ((t : ℝ) * (w - 1)) /
        w ^ (d - ((k : ℤ) + 1) + 1)) / (2 * Real.pi * Complex.I) := by
  have hr : 1 < r.val := r.property
  have hr0 := lt_trans zero_lt_one hr
  have hLaurent := hasSum_schutz_circle_product hr0 (d + 1)
    (fun m : ℕ => (poissonCoeff t m : ℂ)) (fun j : ℕ => ((j + k).choose k : ℂ))
    (fun m => (m : ℤ)) (fun j => -(j : ℤ))
    (fun z => Complex.exp ((t : ℝ) * (z - 1))) (fun z => 1 / (1 - z⁻¹) ^ (k + 1)) _
    (summable_schutz_exponential_radius t.property) (summable_schutz_inverse_binomial_radius hr k)
    (fun z _ => hasSum_schutz_exponential t z)
    (fun z hz => hasSum_schutz_inverse_binomial (hz.symm ▸ hr) k)
    (hasSum_schutz_positive_row t d k)
  let n : ℕ+ := ⟨k + 1, Nat.zero_lt_succ k⟩
  have hTail := Complex.hasSum_ofReal.mpr (hasSum_schutzF_pos n t d)
  have hFn : HasSum (fun m : ℕ => ((if d ≤ (m : ℤ) then
      poissonCoeff t m * polyChoose ((m : ℤ) - d + k) k else 0 : ℝ) : ℂ))
      (schutzF ((k : ℤ) + 1) t d : ℂ) := by
    have hn : (n.val : ℤ) = (k : ℤ) + 1 := by simp [n]
    rw [← hn]
    refine hTail.congr_fun (fun m => ?_)
    have he : (m : ℤ) - d + n.val - 1 = (m : ℤ) - d + k := by omega
    rw [he]
    rfl
  rw [hFn.unique hLaurent, ← circleIntegral.integral_const_mul]
  congr 1
  refine circleIntegral.integral_congr hr0.le (fun z hz => ?_)
  have hz' : ‖z‖ = r.val := by simpa [Metric.mem_sphere, dist_zero_right] using hz
  have hz0 : z ≠ 0 := by
    intro h
    rw [h, norm_zero] at hz'
    exact hr0.ne' hz'.symm
  exact (schutz_positive_integrand z hz0 k d _).symm

end KPZDirectedLandscape.TASEP
