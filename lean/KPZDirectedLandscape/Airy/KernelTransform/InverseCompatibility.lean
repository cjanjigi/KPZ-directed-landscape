module

public import Mathlib.Analysis.Fourier.LpSpace

/-! # Compatibility of the ordinary and L² inverse Fourier transforms -/

public section

open Filter MeasureTheory Set
open scoped BigOperators ENNReal Topology FourierTransform SchwartzMap

namespace KPZDirectedLandscape.Airy

private theorem fourierInvL2_ae_eq_fourierInv {g : ℝ → ℂ}
    (h₁ : Integrable g) (h₂ : MemLp g 2 volume) :
    ⇑((Lp.fourierTransformₗᵢ ℝ ℂ).symm (h₂.toLp g)) =ᵐ[volume] 𝓕⁻ g := by
  let G := h₂.toLp g
  let U : Lp ℂ 2 (volume : Measure ℝ) := 𝓕⁻ G
  change ⇑U =ᵐ[volume] 𝓕⁻ g
  have hc : Continuous (𝓕⁻ g) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      ((innerSL ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ).continuous₂.neg) h₁
  apply ae_eq_of_integral_contDiff_smul_eq
    ((Lp.memLp U).locallyIntegrable (by norm_num)) hc.locallyIntegrable
  intro b hb hbc
  let φ := (hbc.comp_left (g := Complex.ofRealCLM) rfl).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp hb)
  have hflip : (-(innerₗ ℝ : ℝ →ₗ[ℝ] ℝ →ₗ[ℝ] ℝ)).flip = -innerₗ ℝ := by
    apply LinearMap.ext₂
    intro x y
    change -inner ℝ y x = -inner ℝ x y
    rw [real_inner_comm x y]
  exact calc
    (∫ x, b x • U x) = Lp.toTemperedDistribution U φ := by
      rw [Lp.toTemperedDistribution_apply]
      rfl
    _ = Lp.toTemperedDistribution G (𝓕⁻ φ) := by
      rw [← Lp.fourierInv_toTemperedDistribution_eq G, TemperedDistribution.fourierInv_apply]
    _ = ∫ x, (⇑(𝓕⁻ φ : 𝓢(ℝ, ℂ))) x • g x := by
      rw [Lp.toTemperedDistribution_apply]
      apply integral_congr_ae
      filter_upwards [h₂.coeFn_toLp] with x hx
      rw [show G x = g x from hx]
    _ = ∫ x, b x • (𝓕⁻ g) x := by
      have hp := VectorFourier.integral_fourierIntegral_smul_eq_flip
        (μ := volume) (ν := volume) (L := -innerₗ ℝ) Real.continuous_fourierChar
        ((innerSL ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ).continuous₂.neg) φ.integrable h₁
      rw [hflip] at hp
      change (∫ x, (𝓕⁻ (φ : ℝ → ℂ)) x • g x) = ∫ x, φ x • (𝓕⁻ g) x at hp
      rw [SchwartzMap.fourierInv_coe]
      change _ = ∫ x, φ x • (𝓕⁻ g) x
      exact hp

theorem fourierInvL2_ae_eq_integral_of_integrable {g : ℝ → ℂ}
    (h₁ : Integrable g) (h₂ : MemLp g 2 volume) :
    ⇑((Lp.fourierTransformₗᵢ ℝ ℂ).symm (h₂.toLp g)) =ᵐ[volume]
      fun x => ∫ ξ, Complex.exp (Complex.I * ((2 * Real.pi * x * ξ : ℝ) : ℂ)) * g ξ := by
  filter_upwards [fourierInvL2_ae_eq_fourierInv h₁ h₂] with x hx
  rw [hx, Real.fourierInv_eq']
  congr with ξ
  rw [smul_eq_mul]
  congr 2
  rw [show inner ℝ ξ x = ξ * x by exact mul_comm x ξ]
  push_cast
  ring

end KPZDirectedLandscape.Airy
