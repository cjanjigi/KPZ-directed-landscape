module

public import KPZDirectedLandscape.Frozen.Defs.AiryRay
public import KPZDirectedLandscape.Frozen.Defs.AiryRayTangent
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Absolute integrability of the free Airy kernel at zero spatial argument

For the upward rays in MQR (3.10) and ls:695–701, the cubic term
has negative real part on either side of the origin. At positive time it
dominates the linear term outside a bounded interval.
-/

public section

open Filter MeasureTheory Set
open scoped BigOperators ENNReal Topology

namespace KPZDirectedLandscape.Airy

private theorem freeRay_re (u : ℝ) : (airyRay u).re = |u| / 2 := by
  simp [airyRay, Complex.mul_re]

private theorem freeRay_im (u : ℝ) : (airyRay u).im = Real.sqrt 3 / 2 * u := by
  simp [airyRay, Complex.mul_im]

private theorem freeRay_cube (u : ℝ) : airyRay u ^ 3 = ((-|u| ^ 3 : ℝ) : ℂ) := by
  have hs : (Real.sqrt 3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have him : (Real.sqrt 3 / 2 * u) ^ 2 = 3 / 4 * |u| ^ 2 := by
    calc
      _ = (Real.sqrt 3) ^ 2 / 4 * u ^ 2 := by ring
      _ = _ := by rw [hs, sq_abs]
  apply Complex.ext
  · simp only [pow_succ, pow_zero, one_mul, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, freeRay_re, freeRay_im]
    linear_combination -(3 * |u| / 2) * him
  · simp only [pow_succ, pow_zero, one_mul, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_im, freeRay_re, freeRay_im]
    linear_combination -(Real.sqrt 3 / 2 * u) * him

private theorem freeRay_exponent_re (r d u : ℝ) :
    ((r : ℂ) * airyRay u ^ 3 / 3 + (d : ℂ) * airyRay u).re =
      -r * |u| ^ 3 / 3 + d * (|u| / 2) := by
  rw [freeRay_cube]
  norm_num [Complex.add_re, Complex.div_re, Complex.normSq_apply, Complex.mul_re,
    ← Complex.ofReal_pow, freeRay_re]

private theorem freeRay_tail_exponent {r d t : ℝ} (hr : 0 < r) (ht : 1 ≤ t)
    (hd : 3 * |d| / r ≤ t) :
    -r * t ^ 3 / 3 + |d| * (t / 2) ≤ -(r / 6) * t ^ 3 := by
  have ht0 : 0 ≤ t := zero_le_one.trans ht
  have ht_sq : t ≤ t ^ 2 := by
    nlinarith only [mul_nonneg ht0 (sub_nonneg.mpr ht)]
  have hd' : 3 * |d| ≤ r * t ^ 2 := by
    simpa only [mul_comm (t ^ 2) r] using (div_le_iff₀ hr).mp (hd.trans ht_sq)
  have hc := mul_le_mul_of_nonneg_right hd' ht0
  linarith only [hc]

private theorem freeRay_cubic_integrableOn {b : ℝ} (hb : 0 < b) :
    IntegrableOn (fun u : ℝ ↦ Real.exp (-b * u ^ 3)) (Ioi 0) := by
  have h := integrableOn_rpow_mul_exp_neg_mul_rpow
    (p := 3) (s := 0) (by norm_num) (by norm_num) hb
  have hthree : (3 : ℝ) = ((3 : ℕ) : ℝ) := by norm_num
  simpa only [Real.rpow_zero, one_mul, hthree, Real.rpow_natCast] using h

/-- At positive time the normalized free contour integrand is absolutely integrable at
spatial argument zero. -/
theorem integrable_freeAiry_zeroSpace (r : Ioi (0 : ℝ)) (z v : ℝ) :
    Integrable (fun u : ℝ => Complex.exp ((r.val : ℂ) * airyRay u ^ 3 / 3 +
      ((z - v : ℝ) : ℂ) * airyRay u) * airyRayTangent u /
        (2 * (Real.pi : ℂ) * Complex.I)) volume := by
  let d := z - v
  let f := fun u : ℝ ↦ Complex.exp ((r.val : ℂ) * airyRay u ^ 3 / 3 +
    (d : ℂ) * airyRay u) * airyRayTangent u / (2 * (Real.pi : ℂ) * Complex.I)
  change Integrable f volume
  have hRay : Continuous airyRay := by
    unfold airyRay
    fun_prop
  have hTangent : Measurable airyRayTangent := by
    unfold airyRayTangent
    exact (measurable_const.piecewise (measurableSet_Iio (a := (0 : ℝ)))
      measurable_const).add measurable_const
  have hExp : Continuous (fun u : ℝ ↦ Complex.exp ((r.val : ℂ) * airyRay u ^ 3 / 3 +
      (d : ℂ) * airyRay u)) := by
    fun_prop
  have hf : Measurable f := (hExp.measurable.mul hTangent).div_const _
  let C := (max ‖-(1 : ℂ) / 2‖ ‖(1 : ℂ) / 2‖ + ‖Complex.I * (↑(Real.sqrt 3 / 2) : ℂ)‖) /
    ‖2 * (Real.pi : ℂ) * Complex.I‖
  have hC : 0 ≤ C := div_nonneg
    (add_nonneg ((norm_nonneg _).trans (le_max_left _ _)) (norm_nonneg _)) (norm_nonneg _)
  have hnorm (u : ℝ) : ‖f u‖ ≤ C * Real.exp (-r.val * |u| ^ 3 / 3 + |d| * (|u| / 2)) := by
    have ht : ‖airyRayTangent u‖ ≤ max ‖-(1 : ℂ) / 2‖ ‖(1 : ℂ) / 2‖ +
        ‖Complex.I * (↑(Real.sqrt 3 / 2) : ℂ)‖ := by
      unfold airyRayTangent
      refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
      split_ifs
      · exact le_max_left _ _
      · exact le_max_right _ _
    have hlin := mul_le_mul_of_nonneg_right (le_abs_self d)
      (div_nonneg (abs_nonneg u) (by norm_num : (0 : ℝ) ≤ 2))
    dsimp only [f]
    rw [norm_div, norm_mul, Complex.norm_exp, freeRay_exponent_re]
    calc
      _ ≤ Real.exp (-r.val * |u| ^ 3 / 3 + |d| * (|u| / 2)) *
          (max ‖-(1 : ℂ) / 2‖ ‖(1 : ℂ) / 2‖ + ‖Complex.I * (↑(Real.sqrt 3 / 2) : ℂ)‖) /
          ‖2 * (Real.pi : ℂ) * Complex.I‖ :=
        div_le_div_of_nonneg_right
          (mul_le_mul (Real.exp_le_exp.mpr (add_le_add le_rfl hlin)) ht
            (norm_nonneg _) (Real.exp_nonneg _)) (norm_nonneg _)
      _ = _ := by unfold C; ring
  have hr : 0 < r.val := r.property
  let R := max 1 (3 * |d| / r.val)
  have hR : 0 ≤ R := zero_le_one.trans (le_max_left _ _)
  let g := fun u : ℝ ↦ C * Real.exp (-(r.val / 6) * |u| ^ 3)
  have hlarge (u : ℝ) (hu : R ≤ |u|) : ‖f u‖ ≤ g u :=
    (hnorm u).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (freeRay_tail_exponent hr ((le_max_left _ _).trans hu) ((le_max_right _ _).trans hu))) hC)
  have hg_pos : IntegrableOn g (Ioi R) := by
    have hmajorant : IntegrableOn (fun u : ℝ ↦ C * Real.exp (-(r.val / 6) * u ^ 3)) (Ioi 0) :=
      (freeRay_cubic_integrableOn (b := r.val / 6) (by positivity)).const_mul C
    refine (hmajorant.mono_set (Ioi_subset_Ioi hR)).congr_fun ?_ measurableSet_Ioi
    intro u hu
    simp only [g, abs_of_nonneg (hR.trans (le_of_lt (mem_Ioi.mp hu)))]
  have hg_neg : IntegrableOn g (Iio (-R)) := by
    rw [← (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
      (Homeomorph.neg ℝ).measurableEmbedding]
    change IntegrableOn (fun u : ℝ ↦ g (-u)) ((fun u : ℝ ↦ -u) ⁻¹' Iio (-R))
    simpa only [neg_preimage, neg_Iio, neg_neg, g, abs_neg] using hg_pos
  have hf_pos : IntegrableOn f (Ioi R) := hg_pos.mono' hf.aestronglyMeasurable.restrict
    ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun u hu ↦
      hlarge u ((le_of_lt (mem_Ioi.mp hu)).trans (le_abs_self u))))
  have hf_neg : IntegrableOn f (Iio (-R)) := hg_neg.mono' hf.aestronglyMeasurable.restrict
    ((ae_restrict_iff' measurableSet_Iio).mpr (Eventually.of_forall fun u hu ↦
      hlarge u ((le_neg.mpr (le_of_lt (mem_Iio.mp hu))).trans (neg_le_abs u))))
  have hf_mid : IntegrableOn f (Icc (-R) R) := by
    refine Measure.integrableOn_of_bounded measure_Icc_lt_top.ne hf.aestronglyMeasurable
      (M := C * Real.exp (|d| * (R / 2))) ?_
    refine (ae_restrict_iff' measurableSet_Icc).mpr (Eventually.of_forall fun u hu ↦ ?_)
    have habs : |u| ≤ R := abs_le.mpr hu
    have hcubic : -r.val * |u| ^ 3 / 3 ≤ 0 := by
      exact div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hr.le) (pow_nonneg (abs_nonneg _) _))
        (by norm_num)
    have hlin := mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right habs (by norm_num : (0 : ℝ) ≤ 2)) (abs_nonneg d)
    exact (hnorm u).trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr ((add_le_add hcubic hlin).trans_eq (zero_add _))) hC)
  rw [← integrableOn_univ, ← Iio_union_Ici (a := -R),
    ← Icc_union_Ioi_eq_Ici (neg_le_self hR), integrableOn_union, integrableOn_union]
  exact ⟨hf_neg, hf_mid, hf_pos⟩

end KPZDirectedLandscape.Airy
