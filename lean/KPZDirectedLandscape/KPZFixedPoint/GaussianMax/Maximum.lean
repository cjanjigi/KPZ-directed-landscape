module

public import KPZDirectedLandscape.KPZFixedPoint.GaussianMax.GaussianGrid
import KPZDirectedLandscape.KPZFixedPoint.GaussianMax.Exponential
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Layercake

/-! Mesh-independent tails and exponential moments for the Gaussian grid maximum. -/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace KPZDirectedLandscape.KPZFixedPoint

theorem measure_gridAbsMaximum_ge {n : ℕ} (t : Fin (n + 1) → ℝ) (ht : Monotone t)
    (a u : ℝ) (ha : 0 < a) (_hu : 0 ≤ u) :
    gaussianIncrementMeasure t {w | u ≤ gridAbsMaximum w} ≤
      ENNReal.ofReal (2 * Real.exp (a ^ 2 * (t (Fin.last n) - t 0) - a * u)) := by
  let d := a * u - a ^ 2 * (t (Fin.last n) - t 0)
  have hc : (gaussianIncrementMeasure t).real {w | u ≤ gridAbsMaximum w} ≤ 2 / Real.exp d :=
    (le_div_iff₀ (Real.exp_pos d)).mpr (by
      rw [mul_comm]
      exact gaussianGrid_first_crossing ht a u ha.le)
  rw [div_eq_mul_inv, ← Real.exp_neg, show -d = a ^ 2 * (t (Fin.last n) - t 0) - a * u from
    neg_sub _ _] at hc
  rw [← ofReal_measureReal (measure_ne_top (gaussianIncrementMeasure t) _)]
  exact ENNReal.ofReal_le_ofReal hc

private theorem gaussianGrid_integral_tail_bound (C : ℝ) (hC : 0 ≤ C) :
    (∫⁻ v in Ioi (1 : ℝ), ENNReal.ofReal (C * v ^ (-2 : ℝ))) = ENNReal.ofReal C := by
  have hi := (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1)
    (zero_lt_one : (0 : ℝ) < 1)).const_mul C
  have hnn : 0 ≤ᵐ[volume.restrict (Ioi (1 : ℝ))] (fun v => C * v ^ (-2 : ℝ)) := by
    refine (ae_restrict_mem measurableSet_Ioi).mono fun v hv => ?_
    exact mul_nonneg hC (Real.rpow_nonneg (zero_le_one.trans (le_of_lt (mem_Ioi.mp hv))) _)
  rw [← ofReal_integral_eq_lintegral_ofReal hi hnn, integral_const_mul,
    integral_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) (zero_lt_one : (0 : ℝ) < 1)]
  norm_num

theorem integral_exp_gridAbsMaximum_le {n : ℕ} (t : Fin (n + 1) → ℝ) (ht : Monotone t)
    (a : ℝ) (ha : 0 ≤ a) :
    Integrable (fun w => Real.exp (a * gridAbsMaximum w)) (gaussianIncrementMeasure t) ∧
    (∫ w, Real.exp (a * gridAbsMaximum w) ∂gaussianIncrementMeasure t) ≤
      1 + 2 * Real.exp (4 * a ^ 2 * (t (Fin.last n) - t 0)) := by
  rcases ha.eq_or_lt with rfl | ha
  · simp
  let μ := gaussianIncrementMeasure t
  let f (w : Fin n → ℝ) := Real.exp (a * gridAbsMaximum w)
  let C := 2 * Real.exp (4 * a ^ 2 * (t (Fin.last n) - t 0))
  have hC : 0 ≤ C := mul_nonneg (by norm_num) (Real.exp_nonneg _)
  have hfm : Measurable f :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_gridAbsMaximum)).measurable
  have hfn : 0 ≤ᵐ[μ] f := Eventually.of_forall fun _ => Real.exp_nonneg _
  have htail (v : ℝ) (hv : 1 < v) : μ {w | v ≤ f w} ≤ ENNReal.ofReal (C * v ^ (-2 : ℝ)) := by
    have hv0 : 0 < v := zero_lt_one.trans hv
    let u := Real.log v / a
    have hu : 0 ≤ u := div_nonneg (Real.log_nonneg hv.le) ha.le
    have hau : a * u = Real.log v := by
      dsimp [u]
      field_simp
    have he : {w | v ≤ f w} = {w | u ≤ gridAbsMaximum w} := by
      ext w
      change v ≤ Real.exp (a * gridAbsMaximum w) ↔ u ≤ gridAbsMaximum w
      rw [← Real.log_le_iff_le_exp hv0, ← hau, mul_le_mul_iff_right₀ ha]
    rw [he]
    refine (measure_gridAbsMaximum_ge t ht (2 * a) u (by positivity) hu).trans_eq ?_
    rw [Real.rpow_def_of_pos hv0, show (2 * a) ^ 2 = 4 * a ^ 2 by ring,
      show 2 * a * u = 2 * (a * u) by ring, hau]
    rw [show 4 * a ^ 2 * (t (Fin.last n) - t 0) - 2 * Real.log v =
      4 * a ^ 2 * (t (Fin.last n) - t 0) + Real.log v * (-2) by ring, Real.exp_add]
    unfold C
    simp only [mul_assoc]
  have hsmall : (∫⁻ v in Ioc (0 : ℝ) 1, μ {w | v ≤ f w}) ≤ 1 := by
    calc
      _ ≤ ∫⁻ _ in Ioc (0 : ℝ) 1, (1 : ℝ≥0∞) := by
        apply lintegral_mono
        intro v
        exact (measure_mono (subset_univ _)).trans (measure_univ.le)
      _ = 1 := by rw [setLIntegral_const, one_mul, Real.volume_Ioc]; norm_num
  have hlarge : (∫⁻ v in Ioi (1 : ℝ), μ {w | v ≤ f w}) ≤ ENNReal.ofReal C :=
    (setLIntegral_mono' measurableSet_Ioi htail).trans_eq (gaussianGrid_integral_tail_bound C hC)
  have hL : (∫⁻ w, ENNReal.ofReal (f w) ∂μ) ≤ ENNReal.ofReal (1 + C) := by
    rw [lintegral_eq_lintegral_meas_le μ hfn hfm.aemeasurable, ← Ioc_union_Ioi_eq_Ioi zero_le_one,
      lintegral_union measurableSet_Ioi Ioc_disjoint_Ioi_same,
      ENNReal.ofReal_add zero_le_one hC, ENNReal.ofReal_one]
    exact add_le_add hsmall hlarge
  have hi : Integrable f μ :=
    (lintegral_ofReal_ne_top_iff_integrable hfm.aestronglyMeasurable hfn).mp
      (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hL)
  refine ⟨hi, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hi hfn] at hL
  have hr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hL
  rwa [ENNReal.toReal_ofReal (integral_nonneg fun _ => Real.exp_nonneg _),
    ENNReal.toReal_ofReal (add_nonneg zero_le_one hC)] at hr

end KPZDirectedLandscape.KPZFixedPoint
