module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Finite Airy cosine integrals

The two halves of the imaginary segment pair to give the finite real integral
with the normalization in DLMF 9.5.1.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped BigOperators ENNReal Topology

namespace KPZDirectedLandscape.Airy

/-- The finite cosine integral in Airy's real oscillatory representation. -/
noncomputable def airyAiTruncated (R x : ℝ) : ℝ :=
  (∫ t in (0 : ℝ)..R, Real.cos (t ^ 3 / 3 + x * t)) / Real.pi

theorem intervalIntegrable_airyAi_cosine (R x : ℝ) :
    IntervalIntegrable (fun t : ℝ => Real.cos (t ^ 3 / 3 + x * t)) volume 0 R :=
  (show Continuous (fun t : ℝ => Real.cos (t ^ 3 / 3 + x * t)) by
    fun_prop).intervalIntegrable 0 R

/-- The normalized upward Airy integrand on the imaginary axis. -/
noncomputable def airyImaginaryIntegrand (x t : ℝ) : ℂ :=
  let z : ℂ := (t : ℂ) * Complex.I
  Complex.exp (z ^ 3 / 3 - (x : ℂ) * z) / (2 * (Real.pi : ℂ))

private theorem airy_imaginary_exponent (x t : ℝ) :
    let z : ℂ := (t : ℂ) * Complex.I
    z ^ 3 / 3 - (x : ℂ) * z = ((-(t ^ 3 / 3 + x * t) : ℝ) : ℂ) * Complex.I := by
  dsimp only
  have hI : Complex.I ^ 3 = -Complex.I := by
    rw [pow_succ, Complex.I_sq, neg_one_mul]
  push_cast
  rw [mul_pow, hI]
  ring

private theorem airy_imaginary_pair (x t : ℝ) :
    airyImaginaryIntegrand x (-t) + airyImaginaryIntegrand x t =
      ((Real.cos (t ^ 3 / 3 + x * t) / Real.pi : ℝ) : ℂ) := by
  dsimp only [airyImaginaryIntegrand]
  rw [airy_imaginary_exponent, airy_imaginary_exponent]
  have hphase : -((-t) ^ 3 / 3 + x * (-t)) = t ^ 3 / 3 + x * t := by ring
  rw [hphase, Complex.exp_ofReal_mul_I, Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg,
    Complex.ofReal_neg, Complex.ofReal_div, ← add_div]
  have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp
  ring

/-- Pairing the reflected halves of the imaginary segment yields the cosine cutoff. -/
theorem integral_airyImaginaryIntegrand (R x : ℝ) :
    (∫ t in -R..R, airyImaginaryIntegrand x t) = (airyAiTruncated R x : ℂ) := by
  have hc : Continuous (airyImaginaryIntegrand x) := by
    unfold airyImaginaryIntegrand
    fun_prop
  have hn : Continuous (fun t : ℝ ↦ airyImaginaryIntegrand x (-t)) :=
    hc.comp continuous_neg
  have hreflect :
      (∫ t in (0 : ℝ)..R, airyImaginaryIntegrand x (-t)) =
        ∫ t in -R..(0 : ℝ), airyImaginaryIntegrand x t := by
    simpa only [neg_zero] using
      (intervalIntegral.integral_comp_neg (f := airyImaginaryIntegrand x) (a := 0) (b := R))
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable (-R) 0) (hc.intervalIntegrable 0 R), ← hreflect,
    ← intervalIntegral.integral_add (hn.intervalIntegrable 0 R) (hc.intervalIntegrable 0 R)]
  simp_rw [airy_imaginary_pair]
  rw [intervalIntegral.integral_ofReal, intervalIntegral.integral_div, airyAiTruncated]

end KPZDirectedLandscape.Airy
