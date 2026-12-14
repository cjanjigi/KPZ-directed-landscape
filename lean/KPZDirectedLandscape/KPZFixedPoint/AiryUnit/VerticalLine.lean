module

public import KPZDirectedLandscape.Frozen.Defs.AiryKernel
public import KPZDirectedLandscape.Airy.Vertical.Ai
import KPZDirectedLandscape.KPZFixedPoint.AiryHit.AiryVertical
import KPZDirectedLandscape.KPZFixedPoint.AiryUnit.Cube
import KPZDirectedLandscape.Airy.Rays.RayDeformation

/-!
# The unit-time kernel on a positive vertical line

A line of real part `d > max 0 τ` lies in the Gaussian decay region of the
original phase and becomes a positive vertical line after completing the cube.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace KPZDirectedLandscape.KPZFixedPoint

private theorem mqrAiryUnit_vertical_integrand (τ Z u d t : ℝ) (h : d - τ ∈ Ioi (0 : ℝ)) :
    mqrVerticalIntegrand ⟨1, zero_lt_one⟩ (-τ) Z u d t =
      (Real.exp (-(2 * τ ^ 3 / 3) + τ * (Z - u)) : ℂ) *
        Airy.airyVerticalIntegrand ⟨d - τ, h⟩ (u - Z + τ ^ 2) t := by
  let w : ℂ := (d : ℂ) + (t : ℂ) * Complex.I
  change Complex.exp ((1 : ℝ) * w ^ 3 / 3 + ((-τ : ℝ) : ℂ) * w ^ 2 +
      ((Z - u : ℝ) : ℂ) * w) / (2 * (Real.pi : ℂ) * Complex.I) * Complex.I = _
  rw [Complex.ofReal_one, one_mul, mqrAiryUnit_completed_phase, Complex.exp_add,
    ← Complex.ofReal_exp]
  have hw : w - (τ : ℂ) = ((d - τ : ℝ) : ℂ) + (t : ℂ) * Complex.I := by
    push_cast
    dsimp only [w]
    ring
  rw [hw]
  unfold Airy.airyVerticalIntegrand
  dsimp only
  rw [div_mul_eq_mul_div, mul_assoc, mul_div_assoc, mul_div_mul_right _ _ Complex.I_ne_zero]

private theorem mqrAiryUnit_kernel_eq_on_line (τ Z u d : ℝ) (hd : 0 < d)
    (h : 0 < d - τ) :
    airyKernel ⟨1, zero_lt_one⟩ (-τ) Z u =
      Real.exp (-(2 * τ ^ 3 / 3) + τ * (Z - u)) * Airy.airyAi (u - Z + τ ^ 2) := by
  have hdecay : 0 < (⟨1, zero_lt_one⟩ : TASEP.Positive).val * d + -τ := by
    simpa only [one_mul, ← sub_eq_add_neg] using h
  rw [airyKernel, integral_mqrAiryIntegrand_eq_vertical _ _ _ _ d hd hdecay]
  simp_rw [mqrAiryUnit_vertical_integrand τ Z u d _ h]
  rw [integral_const_mul, Airy.airyAi_vertical, ← Complex.ofReal_mul, Complex.ofReal_re]

/-- At time one and spatial parameter zero, the root kernel is the Airy function
evaluated at the difference of its two heights. -/
theorem airyKernel_unit_zero_eq_airyAi (z v : ℝ) :
    airyKernel ⟨1, zero_lt_one⟩ 0 z v = Airy.airyAi (v - z) := by
  rw [airyKernel]
  have h : (∫ t, airyIntegrand ⟨1, zero_lt_one⟩ 0 z v t) =
      (Airy.airyAi (v - z) : ℂ) := by
    rw [← Airy.airyAi_ray_integral]
    apply integral_congr_ae
    filter_upwards with t
    unfold airyIntegrand
    simp only [Complex.ofReal_one, Complex.ofReal_zero, one_mul, zero_mul, add_zero]
    push_cast
    ring_nf
  rw [h, Complex.ofReal_re]

/-- Completing the cube shifts the height difference by `τ ^ 2` at unit time. -/
theorem airyKernel_unit_neg_eq (τ Z u : ℝ) :
    airyKernel ⟨1, zero_lt_one⟩ (-τ) Z u =
      Real.exp (-(2 * τ ^ 3 / 3) + τ * (Z - u)) *
        airyKernel ⟨1, zero_lt_one⟩ 0 0 (u - Z + τ ^ 2) := by
  rw [airyKernel_unit_zero_eq_airyAi, sub_zero]
  let d : ℝ := max 0 τ + 1
  have hd : 0 < d := by
    dsimp only [d]
    linarith only [le_max_left 0 τ]
  have h : 0 < d - τ := by
    dsimp only [d]
    linarith only [le_max_right 0 τ]
  exact mqrAiryUnit_kernel_eq_on_line τ Z u d hd h

end KPZDirectedLandscape.KPZFixedPoint
