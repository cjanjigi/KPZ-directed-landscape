module

public import KPZDirectedLandscape.Airy.Rays.RayDeformation
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

/-!
# Positivity of the Airy function at zero

Reflection of the lower-ray parameter pairs the two halves on the positive
half-line. Their normalized tangents add to the positive real coefficient
`√3 / (2π)`, giving strict positivity directly from the contour
(DLMF (9.5.4) and (9.2.3)).
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped BigOperators ENNReal Topology

namespace KPZDirectedLandscape.Airy

private noncomputable def rayZeroWeight (u : ℝ) : ℝ := Real.exp (-u ^ 3 / 3)

private noncomputable def rayZeroFactor : ℝ := Real.sqrt 3 / (2 * Real.pi)

private theorem ray_zero_weight_integrable : IntegrableOn rayZeroWeight (Ioi 0) := by
  refine (airy_ray_cubic_exp_integrableOn (1 / 3) (by norm_num)).congr_fun ?_ measurableSet_Ioi
  intro u _
  change Real.exp (-(1 / 3) * u ^ 3) = Real.exp (-u ^ 3 / 3)
  rw [show -(1 / 3 : ℝ) * u ^ 3 = -u ^ 3 / 3 by ring]

private theorem ray_zero_pair (u : ℝ) (hu : 0 < u) :
    airyRayIntegrand 0 (-u) + airyRayIntegrand 0 u =
      ((rayZeroFactor * rayZeroWeight u : ℝ) : ℂ) := by
  have he (v : ℝ) (hv : |v| = u) :
      Complex.exp (airyRay v ^ 3 / 3 - ((0 : ℝ) : ℂ) * airyRay v) =
        (rayZeroWeight u : ℂ) := by
    rw [airy_ray_cubic, hv, rayZeroWeight, Complex.ofReal_exp]
    push_cast
    simp
  rw [airyRayIntegrand, airyRayIntegrand, he (-u) (by rw [abs_neg, abs_of_pos hu]),
    he u (abs_of_pos hu), airy_ray_tangent_of_neg (neg_neg_of_pos hu),
    airy_ray_tangent_of_nonneg hu.le]
  unfold rayZeroFactor
  push_cast
  have hp : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp [hp, Complex.I_ne_zero]
  ring

private theorem ray_zero_integral_pair :
    (∫ u : ℝ, airyRayIntegrand 0 u) =
      ((rayZeroFactor * ∫ u in Ioi (0 : ℝ), rayZeroWeight u : ℝ) : ℂ) := by
  let f := airyRayIntegrand 0
  have hf : Integrable f volume := integrable_airyRayIntegrand 0
  have hfneg : Integrable (fun u : ℝ ↦ f (-u)) volume :=
    ((Measure.measurePreserving_neg (volume : Measure ℝ)).integrable_comp_emb
      (Homeomorph.neg ℝ).measurableEmbedding).mpr hf
  have hsplit : (∫ u : ℝ, f u) = (∫ u in Iic (0 : ℝ), f u) + ∫ u in Ioi (0 : ℝ), f u := by
    rw [← setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi hf.integrableOn hf.integrableOn,
      Iic_union_Ioi, Measure.restrict_univ]
  have hreflect : (∫ u in Iic (0 : ℝ), f u) = ∫ u in Ioi (0 : ℝ), f (-u) := by
    simpa only [neg_zero] using (integral_comp_neg_Ioi 0 f).symm
  change (∫ u : ℝ, f u) = _
  rw [hsplit, hreflect, ← integral_add hfneg.integrableOn hf.integrableOn]
  calc
    _ = ∫ u in Ioi (0 : ℝ), ((rayZeroFactor * rayZeroWeight u : ℝ) : ℂ) :=
      setIntegral_congr_fun measurableSet_Ioi (fun u hu ↦ ray_zero_pair u (mem_Ioi.mp hu))
    _ = _ := by rw [integral_complex_ofReal, integral_const_mul]

private theorem ray_zero_weight_integral_pos :
    0 < ∫ u in Ioi (0 : ℝ), rayZeroWeight u := by
  have hs : Function.support rayZeroWeight = univ :=
    eq_univ_of_forall (fun u ↦ (Real.exp_pos (-u ^ 3 / 3)).ne')
  apply (integral_pos_iff_support_of_nonneg (fun _ ↦ (Real.exp_pos _).le)
    ray_zero_weight_integrable).mpr
  change 0 < (volume.restrict (Ioi (0 : ℝ))) (Function.support rayZeroWeight)
  rw [hs, Measure.restrict_apply_univ]
  have hsub : Ioc (0 : ℝ) 1 ⊆ Ioi 0 := fun _ h ↦ h.1
  refine lt_of_lt_of_le ?_ (measure_mono hsub)
  rw [Real.volume_Ioc]
  norm_num

/-- The real Airy function is strictly positive at zero. -/
theorem airyAi_zero_pos : 0 < airyAi 0 := by
  have h : (∫ u, airyRayIntegrand 0 u) = (airyAi 0 : ℂ) := airyAi_ray_integral 0
  rw [ray_zero_integral_pair] at h
  have hvalue : airyAi 0 = rayZeroFactor * ∫ u in Ioi (0 : ℝ), rayZeroWeight u :=
    (Complex.ofReal_injective h).symm
  rw [hvalue]
  exact mul_pos (div_pos (Real.sqrt_pos.2 (by norm_num)) Real.two_pi_pos)
    ray_zero_weight_integral_pos

end KPZDirectedLandscape.Airy
