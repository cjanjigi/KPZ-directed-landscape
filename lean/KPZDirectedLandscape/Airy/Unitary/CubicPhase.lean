module

public import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Cubic phase for the Airy transform

The phase uses the frequency variable of Mathlib's Fourier transform, so the
argument of the cube is `2 * Real.pi * ξ`.
-/

public section

namespace KPZDirectedLandscape.Airy

/-- The cubic multiplier for the Fourier convention with `2π` in the exponent. -/
@[expose] noncomputable def airyPhase (ξ : ℝ) : ℂ :=
  Complex.exp (Complex.I * (((2 * Real.pi * ξ) ^ 3 / 3 : ℝ) : ℂ))

theorem continuous_airyPhase : Continuous airyPhase := by
  unfold airyPhase
  fun_prop

theorem norm_airyPhase (ξ : ℝ) : ‖airyPhase ξ‖ = 1 := by
  unfold airyPhase
  rw [Complex.norm_exp, Complex.mul_re]
  simp only [Complex.I_re, Complex.ofReal_im, zero_mul, mul_zero, sub_zero, Real.exp_zero]

theorem airyPhase_mul_neg (ξ : ℝ) : airyPhase ξ * airyPhase (-ξ) = 1 := by
  have hcubic : (2 * Real.pi * (-ξ)) ^ 3 / 3 = -((2 * Real.pi * ξ) ^ 3 / 3) := by
    ring
  unfold airyPhase
  rw [← Complex.exp_add, hcubic, Complex.ofReal_neg, mul_neg, add_neg_cancel, Complex.exp_zero]

end KPZDirectedLandscape.Airy
