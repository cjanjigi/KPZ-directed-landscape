module

public import KPZDirectedLandscape.Airy.Unitary.Isometry
public import KPZDirectedLandscape.Airy.RealIntegral.FiniteCosine
public import KPZDirectedLandscape.Airy.Vertical.Ai
import KPZDirectedLandscape.Airy.Derivatives.Differentiate
import KPZDirectedLandscape.Airy.KernelTransform.FourierCompatibility
import KPZDirectedLandscape.Airy.KernelTransform.InverseCompatibility
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator

/-!
# Finite frequency cutoffs for the Airy transform

On a bounded frequency interval, Fubini gives a kernel with the cosine
cutoff of DLMF §9.5(i), (9.5.1). Reflection in the forward transform
gives the spatial argument `x + y`.
-/

public section

open Filter MeasureTheory Set
open scoped BigOperators ENNReal Topology FourierTransform

namespace KPZDirectedLandscape.Airy

private theorem integrableOn_airy_compact_of_memLp {f : ℝ → ℂ} {K : Set ℝ}
    (hf : MemLp f 2 volume) (hK : IsCompact K) : IntegrableOn f K volume := by
  let : IsFiniteMeasure (volume.restrict K) := isFiniteMeasure_restrict.mpr hK.measure_lt_top.ne
  exact (hf.restrict K).integrable (by norm_num)

private theorem eq_airy_support_indicator (f : ℝ → ℂ) : (tsupport f).indicator f = f :=
  Set.indicator_eq_self.mpr (subset_tsupport f)

theorem integrable_airy_compact_input {f : ℝ → ℂ}
    (hf : MemLp f 2 volume) (hc : HasCompactSupport f) : Integrable f := by
  rw [← eq_airy_support_indicator f, integrable_indicator_iff (isClosed_tsupport f).measurableSet]
  exact integrableOn_airy_compact_of_memLp hf hc

theorem integrable_mul_airy_compact_input {f a : ℝ → ℂ}
    (hf : Integrable f) (hc : HasCompactSupport f) (ha : Continuous a) :
    Integrable (fun y => a y * f y) := by
  obtain ⟨C, hC⟩ := hc.bddAbove_image ha.norm.continuousOn
  have hbound : ∀ y, ‖a y * f y‖ ≤ max C 0 * ‖f y‖ := by
    intro y
    by_cases hy : y ∈ tsupport f
    · rw [norm_mul]
      exact mul_le_mul_of_nonneg_right ((hC (mem_image_of_mem _ hy)).trans (le_max_left _ _))
        (norm_nonneg _)
    · have hzero : f y = 0 := by
        by_contra hs
        exact hy (subset_tsupport f hs)
      simp [hzero]
  exact (hf.norm.const_mul (max C 0)).mono'
    (ha.aestronglyMeasurable.mul hf.aestronglyMeasurable) (ae_of_all _ hbound)

theorem integrable_airyAi_mul_of_hasCompactSupport {f : ℝ → ℂ}
    (hf : MemLp f 2 volume) (hc : HasCompactSupport f) (x : ℝ) :
    Integrable (fun y => (airyAi (x + y) : ℂ) * f y) volume :=
  integrable_mul_airy_compact_input (integrable_airy_compact_input hf hc) hc
    (Complex.continuous_ofReal.comp (contDiff_airyAi.continuous.comp
      (continuous_const.add continuous_id)))

private theorem ordinary_fourier_airy_exp (f : ℝ → ℂ) (x : ℝ) :
    𝓕 f x = ∫ y, Complex.exp (-Complex.I * ((2 * Real.pi * x * y : ℝ) : ℂ)) * f y := by
  rw [Real.fourier_real_eq_integral_exp_smul]
  congr with y
  rw [smul_eq_mul]
  congr 2
  push_cast
  ring

/-- The ordinary Fourier transform followed by reflection and the cubic phase. -/
@[expose] noncomputable def airyFourierInput (f : ℝ → ℂ) (ξ : ℝ) : ℂ :=
  airyPhase ξ * 𝓕 f (-ξ)

private theorem ae_eq_airyFourierInput {f : ℝ → ℂ}
    (h₁ : Integrable f) (h₂ : MemLp f 2 volume) :
    (fun ξ => airyPhase ξ * Lp.fourierTransformₗᵢ ℝ ℂ (h₂.toLp f) (-ξ)) =ᵐ[volume]
      airyFourierInput f := by
  have heq : ⇑(Lp.fourierTransformₗᵢ ℝ ℂ (h₂.toLp f)) =ᵐ[volume] 𝓕 f := by
    filter_upwards [fourierL2_ae_eq_integral_of_integrable h₁ h₂] with x hx
    exact hx.trans (ordinary_fourier_airy_exp f x).symm
  have hr := (Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving.ae_eq_comp heq
  filter_upwards [hr] with ξ hξ
  exact congrArg (airyPhase ξ * ·) hξ

theorem memLp_airyFourierInput {f : ℝ → ℂ} (h₁ : Integrable f) (h₂ : MemLp f 2 volume) :
    MemLp (airyFourierInput f) 2 volume := by
  have hr : MemLp (fun ξ => Lp.fourierTransformₗᵢ ℝ ℂ (h₂.toLp f) (-ξ)) 2 volume :=
    (Lp.memLp (Lp.fourierTransformₗᵢ ℝ ℂ (h₂.toLp f))).comp_measurePreserving
      (Measure.measurePreserving_neg volume)
  have hm : MemLp (fun ξ => airyPhase ξ * Lp.fourierTransformₗᵢ ℝ ℂ (h₂.toLp f) (-ξ))
      2 volume :=
    hr.of_le (continuous_airyPhase.aestronglyMeasurable.mul hr.aestronglyMeasurable)
      (ae_of_all _ fun ξ => by simp [norm_airyPhase])
  exact (memLp_congr_ae (ae_eq_airyFourierInput h₁ h₂)).mp hm

theorem airyTransform_eq_inverse_airyFourierInput {f : ℝ → ℂ}
    (h₁ : Integrable f) (h₂ : MemLp f 2 volume) :
    airyTransform (h₂.toLp f) =
      (Lp.fourierTransformₗᵢ ℝ ℂ).symm ((memLp_airyFourierInput h₁ h₂).toLp _) := by
  unfold airyTransform
  apply congrArg ((Lp.fourierTransformₗᵢ ℝ ℂ).symm : Lp ℂ 2 volume → Lp ℂ 2 volume)
  apply Lp.ext
  refine (MemLp.coeFn_toLp _).trans ?_
  refine Filter.EventuallyEq.trans ?_ (MemLp.coeFn_toLp (memLp_airyFourierInput h₁ h₂)).symm
  have hcomp := Lp.coeFn_compMeasurePreserving (Lp.fourierTransformₗᵢ ℝ ℂ (h₂.toLp f))
    (Measure.measurePreserving_neg (volume : Measure ℝ))
  filter_upwards [hcomp, ae_eq_airyFourierInput h₁ h₂] with ξ hξ heq
  exact (congrArg (airyPhase ξ * ·) hξ).trans heq

theorem memLp_airyFrequencyCutoff {f : ℝ → ℂ} (h₁ : Integrable f) (h₂ : MemLp f 2 volume)
    (T : ℝ) : MemLp ((Icc (-T) T).indicator (airyFourierInput f)) 2 volume :=
  (memLp_airyFourierInput h₁ h₂).indicator measurableSet_Icc

private noncomputable def airyCutoffPhase (z ξ : ℝ) : ℂ :=
  Complex.exp (Complex.I * ((2 * Real.pi * z * ξ : ℝ) : ℂ))

private theorem airy_cutoff_phase_identity (x y ξ : ℝ) :
    airyCutoffPhase x ξ * airyPhase ξ *
        Complex.exp (-Complex.I * ((2 * Real.pi * (-ξ) * y : ℝ) : ℂ)) =
      Complex.exp (Complex.I * (((2 * Real.pi * ξ) ^ 3 / 3 + (x + y) * (2 * Real.pi * ξ) : ℝ) : ℂ)) := by
  unfold airyCutoffPhase airyPhase
  rw [← Complex.exp_add, ← Complex.exp_add]
  congr 1
  push_cast
  ring

private theorem integral_airy_cutoff_exp {T : ℝ} (hT : 0 ≤ T) (z : ℝ) :
    (∫ ξ in Icc (-T) T,
        Complex.exp (Complex.I * (((2 * Real.pi * ξ) ^ 3 / 3 + z * (2 * Real.pi * ξ) : ℝ) : ℂ))) =
      (airyAiTruncated (2 * Real.pi * T) z : ℂ) := by
  let c : ℝ := 2 * Real.pi
  have hc : 0 < c := mul_pos (by norm_num) Real.pi_pos
  let E : ℝ → ℂ := fun t => Complex.exp (Complex.I * ((t ^ 3 / 3 + z * t : ℝ) : ℂ))
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith)]
  change (∫ ξ in -T..T, E (c * ξ)) = _
  rw [intervalIntegral.integral_comp_mul_left E hc.ne', mul_neg]
  have hE (t : ℝ) : c⁻¹ • E t = airyImaginaryIntegrand z (-t) := by
    unfold E airyImaginaryIntegrand c
    dsimp only
    rw [Complex.real_smul, Complex.ofReal_inv]
    push_cast only [Complex.ofReal_neg, Complex.ofReal_mul, Complex.ofReal_ofNat,
      Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_pow]
    conv_rhs => rw [div_eq_inv_mul]
    have hI : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, Complex.I_sq, neg_one_mul]
    rw [mul_pow, hI]
    apply congrArg ((2 * (Real.pi : ℂ))⁻¹ * ·)
    apply congrArg Complex.exp
    ring
  rw [← intervalIntegral.integral_smul]
  simp_rw [hE]
  rw [intervalIntegral.integral_comp_neg, neg_neg, integral_airyImaginaryIntegrand]

private theorem inverse_airy_slab_integral {f : ℝ → ℂ} (hf : Integrable f)
    {T : ℝ} (hT : 0 ≤ T) (x : ℝ) :
    (∫ ξ in Icc (-T) T, airyCutoffPhase x ξ * airyFourierInput f ξ) =
      ∫ y, (airyAiTruncated (2 * Real.pi * T) (x + y) : ℂ) * f y := by
  let ν := (volume : Measure ℝ).restrict (Icc (-T) T)
  let K : ℝ → ℝ → ℂ := fun ξ y =>
    Complex.exp (Complex.I * (((2 * Real.pi * ξ) ^ 3 / 3 + (x + y) * (2 * Real.pi * ξ) : ℝ) : ℂ))
  have hK : Continuous (Function.uncurry K) := by unfold K Function.uncurry; fun_prop
  have hnorm (ξ y : ℝ) : ‖K ξ y‖ = 1 := Complex.norm_exp_I_mul_ofReal _
  let : IsFiniteMeasure ν :=
    isFiniteMeasure_restrict.mpr (isCompact_Icc.measure_lt_top (μ := volume)).ne
  have hprod : Integrable (Function.uncurry fun ξ y => K ξ y * f y) (ν.prod volume) := by
    apply ((integrable_const (1 : ℝ) (μ := ν)).mul_prod hf.norm).mono
      (hK.aestronglyMeasurable.mul hf.aestronglyMeasurable.comp_snd)
    exact ae_of_all _ fun ⟨ξ, y⟩ => by simp [Function.uncurry, hnorm]
  calc
    _ = ∫ ξ, ∫ y, K ξ y * f y ∂volume ∂ν := by
      apply integral_congr_ae
      refine ae_of_all _ fun ξ => ?_
      change airyCutoffPhase x ξ * airyFourierInput f ξ = ∫ y, K ξ y * f y
      rw [airyFourierInput, ordinary_fourier_airy_exp, ← mul_assoc, ← integral_const_mul]
      apply integral_congr_ae
      refine ae_of_all _ fun y => ?_
      change _ * (_ * f y) = K ξ y * f y
      rw [← mul_assoc, airy_cutoff_phase_identity]
    _ = ∫ y, ∫ ξ, K ξ y * f y ∂ν := integral_integral_swap hprod
    _ = _ := by
      apply integral_congr_ae
      refine ae_of_all _ fun y => ?_
      change (∫ ξ, K ξ y * f y ∂ν) = _
      rw [integral_mul_const]
      exact congrArg (· * f y) (integral_airy_cutoff_exp hT (x + y))

theorem inverse_airyFrequencyCutoff_ae_eq {f : ℝ → ℂ} (h₁ : Integrable f)
    (h₂ : MemLp f 2 volume) {T : ℝ} (hT : 0 ≤ T) :
    ⇑((Lp.fourierTransformₗᵢ ℝ ℂ).symm ((memLp_airyFrequencyCutoff h₁ h₂ T).toLp _))
      =ᵐ[volume] fun x => ∫ y, (airyAiTruncated (2 * Real.pi * T) (x + y) : ℂ) * f y := by
  have hcut : Integrable ((Icc (-T) T).indicator (airyFourierInput f)) :=
    (integrableOn_airy_compact_of_memLp (memLp_airyFourierInput h₁ h₂)
      isCompact_Icc).integrable_indicator measurableSet_Icc
  filter_upwards [fourierInvL2_ae_eq_integral_of_integrable hcut
    (memLp_airyFrequencyCutoff h₁ h₂ T)] with x hx
  rw [hx]
  change (∫ ξ, airyCutoffPhase x ξ * (Icc (-T) T).indicator (airyFourierInput f) ξ) = _
  trans (∫ ξ in Icc (-T) T, airyCutoffPhase x ξ * airyFourierInput f ξ)
  · rw [← integral_indicator measurableSet_Icc]
    apply integral_congr_ae
    refine ae_of_all _ fun ξ => ?_
    by_cases hξ : ξ ∈ Icc (-T) T <;> simp [hξ]
  · exact inverse_airy_slab_integral h₁ hT x

end KPZDirectedLandscape.Airy
