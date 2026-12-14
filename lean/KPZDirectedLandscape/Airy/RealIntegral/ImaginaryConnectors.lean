module

public import KPZDirectedLandscape.Airy.RealIntegral.FiniteCosine
public import KPZDirectedLandscape.Airy.Vertical.GaussianLine
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Horizontal connectors to the imaginary Airy segment

Integrating the exponential envelope along a connector gives reciprocal
quadratic decay in its height, including when its left endpoint is on the
imaginary axis.
-/

public section

open Filter MeasureTheory Set
open scoped BigOperators ENNReal Topology

namespace KPZDirectedLandscape.Airy

private noncomputable def airyImaginaryContour (x : ℝ) (z : ℂ) : ℂ :=
  Complex.exp (z ^ 3 / 3 - (x : ℂ) * z) / (2 * (Real.pi : ℂ) * Complex.I)

private theorem airy_imaginary_contour_tangent (x : ℝ) (z : ℂ) :
    Complex.I * airyImaginaryContour x z =
      Complex.exp (z ^ 3 / 3 - (x : ℂ) * z) / (2 * (Real.pi : ℂ)) := by
  unfold airyImaginaryContour
  rw [← mul_div_assoc, mul_comm Complex.I, mul_div_mul_right _ _ Complex.I_ne_zero]

private noncomputable def airyImaginaryConnector (x t : ℝ) : ℂ :=
  ∫ q : ℝ in (0 : ℝ)..1, airyImaginaryContour x (q + t * Complex.I)

private theorem airy_imaginary_rectangle (x R : ℝ) :
    airyImaginaryConnector x (-R) - airyImaginaryConnector x R +
      (∫ t in -R..R, airyVerticalIntegrand ⟨1, zero_lt_one⟩ x t) -
      (airyAiTruncated R x : ℂ) = 0 := by
  have hd : Differentiable ℂ (airyImaginaryContour x) := by
    unfold airyImaginaryContour
    fun_prop
  have hr := Complex.integral_boundary_rect_eq_zero_of_differentiableOn
    (airyImaginaryContour x) (((-R : ℝ) : ℂ) * Complex.I)
    (1 + (R : ℂ) * Complex.I) hd.differentiableOn
  have hi := integral_airyImaginaryIntegrand R x
  rw [← hi]
  simpa [Complex.mul_re, Complex.mul_im, Algebra.smul_def, airyImaginaryConnector,
    ← intervalIntegral.integral_const_mul, airy_imaginary_contour_tangent,
    airyVerticalIntegrand, airyImaginaryIntegrand] using hr

private theorem airy_imaginary_connector_norm (x q t : ℝ) :
    ‖airyImaginaryContour x (q + t * Complex.I)‖ =
      Real.exp (q ^ 3 / 3 - q * x - q * t ^ 2) / (2 * Real.pi) := by
  unfold airyImaginaryContour
  rw [norm_div, Complex.norm_exp, airy_vertical_exponent_re, norm_mul, Complex.norm_I, mul_one]
  have hden : 2 * (Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) := by push_cast; rfl
  rw [hden, Complex.norm_real, Real.norm_of_nonneg Real.two_pi_pos.le]

private theorem airy_imaginary_connector_exponent_le {M x q t : ℝ}
    (hx : |x| ≤ M) (hq : q ∈ Ioc (0 : ℝ) 1) :
    q ^ 3 / 3 - q * x - q * t ^ 2 ≤ -(t ^ 2 - M - 1 / 3) * q := by
  have hcub : q ^ 3 ≤ q := by
    have hsq : q ^ 2 ≤ 1 := by
      simpa only [one_pow] using pow_le_pow_left₀ hq.1.le hq.2 2
    simpa only [← pow_succ, one_mul] using mul_le_mul_of_nonneg_right hsq hq.1.le
  have hlin := mul_le_mul_of_nonneg_left ((neg_le_abs x).trans hx) hq.1.le
  nlinarith only [hcub, hlin]

private theorem norm_airyImaginaryConnector_le {M x t : ℝ}
    (hx : |x| ≤ M) (hk : 0 < t ^ 2 - M - 1 / 3) :
    ‖airyImaginaryConnector x t‖ ≤ (t ^ 2 - M - 1 / 3)⁻¹ / (2 * Real.pi) := by
  let k := t ^ 2 - M - 1 / 3
  let g : ℝ → ℝ := fun q ↦ Real.exp (-k * q)
  have hc : Continuous g := by
    dsimp only [g]
    fun_prop
  have hinterval :
      ‖airyImaginaryConnector x t‖ ≤ ∫ q in (0 : ℝ)..1, g q / (2 * Real.pi) := by
    unfold airyImaginaryConnector
    refine intervalIntegral.norm_integral_le_of_norm_le zero_le_one
      (Eventually.of_forall fun q hq ↦ ?_) ((hc.div_const _).intervalIntegrable 0 1)
    rw [airy_imaginary_connector_norm]
    exact div_le_div_of_nonneg_right
      (Real.exp_le_exp.mpr (airy_imaginary_connector_exponent_le (t := t) hx hq))
      Real.two_pi_pos.le
  have hmajorant : (∫ q in (0 : ℝ)..1, g q) ≤ ∫ q in Ioi (0 : ℝ), g q := by
    rw [intervalIntegral.integral_of_le zero_le_one]
    exact setIntegral_mono_set (integrableOn_exp_mul_Ioi (neg_neg_of_pos hk) 0)
      (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)
      (Eventually.of_forall fun _ hq ↦ hq.1)
  have hmass : (∫ q in Ioi (0 : ℝ), g q) = k⁻¹ := by
    rw [integral_exp_mul_Ioi (a := -k) (neg_neg_of_pos hk) 0]
    simp only [mul_zero, Real.exp_zero, div_neg, neg_div, neg_neg, one_div]
  rw [intervalIntegral.integral_div] at hinterval
  exact hinterval.trans (div_le_div_of_nonneg_right (hmajorant.trans_eq hmass) Real.two_pi_pos.le)

/-- The cutoff on the unit line differs from the cosine cutoff by two horizontal integrals. -/
theorem norm_airy_unit_cutoff_sub_truncated_le {M x R : ℝ}
    (hx : |x| ≤ M) (hR : 0 < R ^ 2 - M - 1 / 3) :
    ‖(∫ t in -R..R, airyVerticalIntegrand ⟨1, zero_lt_one⟩ x t) -
      (airyAiTruncated R x : ℂ)‖ ≤
      2 * ((R ^ 2 - M - 1 / 3)⁻¹ / (2 * Real.pi)) := by
  have hb := norm_airyImaginaryConnector_le hx hR
  have ht := norm_airyImaginaryConnector_le (t := -R) hx (by rwa [neg_sq])
  have heq :
      (∫ t in -R..R, airyVerticalIntegrand ⟨1, zero_lt_one⟩ x t) -
        (airyAiTruncated R x : ℂ) =
        airyImaginaryConnector x R - airyImaginaryConnector x (-R) := by
    linear_combination airy_imaginary_rectangle x R
  rw [heq]
  calc
    _ ≤ ‖airyImaginaryConnector x R‖ + ‖airyImaginaryConnector x (-R)‖ := norm_sub_le _ _
    _ ≤ _ := by
      rw [neg_sq] at ht
      rw [two_mul]
      exact add_le_add hb ht

end KPZDirectedLandscape.Airy
