module

public import KPZDirectedLandscape.Airy.Unitary.Multiplier
public import Mathlib.Analysis.Fourier.LpSpace

/-!
# The involutive Airy isometry

Following KP3 proof route 3, conjugate the reflected cubic multiplier by the
L² Fourier isometry. The two phases cancel after reflection, giving the
involution used in Tracy–Widom, §IV.B, p. 171, Lemma 2.
-/

public section

open Filter MeasureTheory Set
open scoped BigOperators ENNReal Topology

namespace KPZDirectedLandscape.Airy

/-- Fourier reflection followed by the cubic multiplier and inverse Fourier transform. -/
@[expose] noncomputable def airyTransform (f : Lp ℂ 2 (volume : Measure ℝ)) :
    Lp ℂ 2 (volume : Measure ℝ) := by
  let F := Lp.fourierTransformₗᵢ ℝ ℂ
  let g : Lp ℂ 2 (volume : Measure ℝ) := Lp.compMeasurePreserving (- · : ℝ → ℝ)
    (Measure.measurePreserving_neg (volume : Measure ℝ)) (F f)
  let h : ℝ → ℂ := fun ξ => airyPhase ξ * g ξ
  have hh : MemLp h 2 volume := (Lp.memLp g).of_le
    ((show Continuous airyPhase by unfold airyPhase; fun_prop).aestronglyMeasurable.mul
      (Lp.aestronglyMeasurable g)) (ae_of_all _ fun ξ => by simp [h, norm_airyPhase])
  exact F.symm (hh.toLp h)

local notation "AiryL2" => Lp ℂ 2 (volume : Measure ℝ)

private noncomputable abbrev airyFourier : AiryL2 ≃ₗᵢ[ℂ] AiryL2 :=
  Lp.fourierTransformₗᵢ ℝ ℂ

private theorem measurePreserving_airyNeg :
    MeasurePreserving (- · : ℝ → ℝ) (volume : Measure ℝ) volume :=
  Measure.measurePreserving_neg volume

private noncomputable def reflectedAiryMultiplier : AiryL2 →ₗᵢ[ℂ] AiryL2 :=
  airyPhaseMultiplier.comp (Lp.compMeasurePreservingₗᵢ ℂ _ measurePreserving_airyNeg)

private theorem coeFn_reflectedAiryMultiplier (g : AiryL2) :
    ⇑(reflectedAiryMultiplier g) =ᵐ[volume] fun ξ => airyPhase ξ * g (-ξ) := by
  let reflected : AiryL2 := Lp.compMeasurePreserving (- · : ℝ → ℝ) measurePreserving_airyNeg g
  change ⇑(airyPhaseMultiplier reflected) =ᵐ[volume] _
  filter_upwards [coeFn_airyPhaseMultiplier reflected,
    Lp.coeFn_compMeasurePreserving g measurePreserving_airyNeg] with ξ hMul hReflect
  change reflected ξ = g (-ξ) at hReflect
  rw [hMul, hReflect]

private theorem reflectedAiryMultiplier_involutive : Function.Involutive reflectedAiryMultiplier := by
  intro g
  apply Lp.ext
  have hNeg := measurePreserving_airyNeg.quasiMeasurePreserving.ae_eq_comp
    (coeFn_reflectedAiryMultiplier g)
  filter_upwards [coeFn_reflectedAiryMultiplier (reflectedAiryMultiplier g), hNeg]
    with ξ hOuter hInner
  change reflectedAiryMultiplier g (-ξ) = airyPhase (-ξ) * g (-(-ξ)) at hInner
  rw [hOuter, hInner, neg_neg, ← mul_assoc, airyPhase_mul_neg, one_mul]

private theorem airyTransform_eq_fourier_conjugate (f : AiryL2) :
    airyTransform f = airyFourier.symm (reflectedAiryMultiplier (airyFourier f)) := by
  unfold airyTransform
  apply congrArg airyFourier.symm
  apply Lp.ext
  exact (MemLp.coeFn_toLp _).trans (coeFn_airyPhaseMultiplier _).symm

theorem norm_airyTransform (f : Lp ℂ 2 (volume : Measure ℝ)) :
    ‖airyTransform f‖ = ‖f‖ := by
  rw [airyTransform_eq_fourier_conjugate, LinearIsometryEquiv.norm_map,
    LinearIsometry.norm_map, LinearIsometryEquiv.norm_map]

theorem airyTransform_involutive : Function.Involutive airyTransform := by
  intro f
  rw [airyTransform_eq_fourier_conjugate (airyTransform f),
    airyTransform_eq_fourier_conjugate f, LinearIsometryEquiv.apply_symm_apply,
    reflectedAiryMultiplier_involutive, LinearIsometryEquiv.symm_apply_apply]

private noncomputable def reflectedAiryEquiv : AiryL2 ≃ₗᵢ[ℂ] AiryL2 where
  __ := reflectedAiryMultiplier.toLinearMap
  invFun := reflectedAiryMultiplier
  left_inv := reflectedAiryMultiplier_involutive
  right_inv := reflectedAiryMultiplier_involutive
  norm_map' := reflectedAiryMultiplier.norm_map

theorem existsUnique_airyTransform_isometry :
    ∃! U : Lp ℂ 2 (volume : Measure ℝ) ≃ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure ℝ),
      ∀ f, U f = airyTransform f := by
  let U := (airyFourier.trans reflectedAiryEquiv).trans airyFourier.symm
  have hU (f : AiryL2) : U f = airyTransform f :=
    (airyTransform_eq_fourier_conjugate f).symm
  exact ⟨U, hU, fun V hV => LinearIsometryEquiv.ext fun f => (hV f).trans (hU f).symm⟩

end KPZDirectedLandscape.Airy
