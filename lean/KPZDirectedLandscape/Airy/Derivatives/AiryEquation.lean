module

public import KPZDirectedLandscape.Airy.Derivatives.Differentiate
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The Airy differential equation

Integrating the tangent derivative along the unit line gives a difference of
endpoint values. Gaussian decay makes both values vanish in the improper
integral, yielding the ordinary second-order Airy equation (DLMF 9.2.1).
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped BigOperators ENNReal Topology

namespace KPZDirectedLandscape.Airy

private noncomputable def airyUnitExponential (x t : ℝ) : ℂ :=
  Complex.exp (airyUnitPoint t ^ 3 / 3 - (x : ℂ) * airyUnitPoint t)

private noncomputable def airyUnitTangent (x t : ℝ) : ℂ :=
  Complex.I * (airyUnitPoint t ^ 2 - (x : ℂ)) * airyUnitExponential x t

private theorem hasDerivAt_airyUnitExponential (x t : ℝ) :
    HasDerivAt (airyUnitExponential x) (airyUnitTangent x t) t := by
  have hz : HasDerivAt airyUnitPoint Complex.I t := by
    change HasDerivAt (fun s : ℝ ↦ 1 + (s : ℂ) * Complex.I) Complex.I t
    simpa only [id_eq, Complex.ofReal_one, one_mul] using
      (((hasDerivAt_id t).ofReal_comp).mul_const Complex.I).const_add (1 : ℂ)
  have he := ((hz.pow 3).div_const (3 : ℂ)).sub (hz.const_mul (x : ℂ))
  have hd := he.cexp
  change HasDerivAt (fun s : ℝ ↦ Complex.exp (airyUnitPoint s ^ 3 / 3 -
    (x : ℂ) * airyUnitPoint s)) _ t
  convert hd using 1
  unfold airyUnitTangent airyUnitExponential
  norm_num
  ring

private theorem airy_unit_tangent_eq_moments (x t : ℝ) :
    airyUnitTangent x t = (Complex.I * (2 * (Real.pi : ℂ))) *
      (airyUnitMoment 2 (x : ℂ) t - (x : ℂ) * airyUnitMoment 0 (x : ℂ) t) := by
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  simp only [airyUnitTangent, airyUnitExponential, airyUnitMoment, pow_zero, one_mul]
  field_simp

private theorem tendsto_airyUnitExponential (x : ℝ) :
    Tendsto (airyUnitExponential x) atTop (𝓝 0) ∧
      Tendsto (fun R : ℝ ↦ airyUnitExponential x (-R)) atTop (𝓝 0) := by
  have hnorm (t : ℝ) : ‖airyUnitExponential x t‖ = Real.exp (1 / 3 - t ^ 2 - x) := by
    rw [airyUnitExponential, Complex.norm_exp, airy_unit_exponent_re]
    simp only [Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
  have hsq : Tendsto (fun R : ℝ ↦ R ^ 2) atTop atTop := tendsto_pow_atTop two_ne_zero
  have he : Tendsto (fun R : ℝ ↦ Real.exp (1 / 3 - R ^ 2 - x)) atTop (𝓝 0) := by
    apply Real.tendsto_exp_atBot.comp
    refine tendsto_atBot.2 fun M ↦ ?_
    filter_upwards [hsq.eventually_ge_atTop (1 / 3 - x - M)] with R hR
    linarith
  constructor
  · rw [tendsto_zero_iff_norm_tendsto_zero]
    simpa only [hnorm] using he
  · rw [tendsto_zero_iff_norm_tendsto_zero]
    simpa only [hnorm, neg_sq] using he

private theorem integral_airyUnitTangent (x : ℝ) :
    ∫ t, airyUnitTangent x t = 0 := by
  have hi : Integrable (airyUnitTangent x) volume := by
    have ht : airyUnitTangent x = fun t ↦ (Complex.I * (2 * (Real.pi : ℂ))) *
        (airyUnitMoment 2 (x : ℂ) t - (x : ℂ) * airyUnitMoment 0 (x : ℂ) t) :=
      funext (airy_unit_tangent_eq_moments x)
    rw [ht]
    exact ((integrable_airyUnitMoment 2 (x : ℂ)).sub
      ((integrable_airyUnitMoment 0 (x : ℂ)).const_mul (x : ℂ))).const_mul _
  have hfull : Tendsto (fun R : ℝ ↦ ∫ t in -R..R, airyUnitTangent x t) atTop
      (𝓝 (∫ t, airyUnitTangent x t)) :=
    intervalIntegral_tendsto_integral hi tendsto_neg_atTop_atBot tendsto_id
  obtain ⟨hpos, hneg⟩ := tendsto_airyUnitExponential x
  have hends : Tendsto (fun R : ℝ ↦ airyUnitExponential x R - airyUnitExponential x (-R))
      atTop (𝓝 0) := by simpa only [sub_zero] using hpos.sub hneg
  have hzero := hends.congr fun R ↦
    (intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ ↦ hasDerivAt_airyUnitExponential x t) hi.intervalIntegrable).symm
  exact tendsto_nhds_unique hfull hzero

private theorem airy_moment_integral_two_ofReal (x : ℝ) :
    airyMomentIntegral 2 (x : ℂ) = (x : ℂ) * airyMomentIntegral 0 (x : ℂ) := by
  have h := integral_airyUnitTangent x
  simp_rw [airy_unit_tangent_eq_moments] at h
  rw [integral_const_mul,
    integral_sub (integrable_airyUnitMoment 2 (x : ℂ))
      ((integrable_airyUnitMoment 0 (x : ℂ)).const_mul (x : ℂ)),
    integral_const_mul] at h
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left
    (mul_ne_zero Complex.I_ne_zero (mul_ne_zero two_ne_zero hpi)))

theorem airyAi_ode (x : ℝ) : deriv (deriv airyAi) x = x * airyAi x := by
  rw [(hasDerivAt_deriv_airyAi_moment x).deriv, airy_moment_integral_two_ofReal,
    airy_moment_integral_zero_ofReal, Complex.mul_re]
  simp only [Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

end KPZDirectedLandscape.Airy
