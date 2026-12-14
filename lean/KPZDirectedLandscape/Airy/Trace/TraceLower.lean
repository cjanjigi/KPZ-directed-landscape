module

public import KPZDirectedLandscape.Airy.Trace.Diagonal
import KPZDirectedLandscape.Airy.Derivatives.Differentiate
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
Positivity at the origin and continuity give positive integrals on the
positive half-line. The translated diagonal integral then gives a uniform
lower bound on the negative half-line and linear growth of its trace.
-/

public section

namespace KPZDirectedLandscape.Airy

open Filter MeasureTheory Set
open scoped BigOperators ENNReal Topology

private theorem airy_halfLine_integral_pos {f : ℝ → ℝ} (hf : Continuous f)
    (hnonneg : ∀ x, 0 ≤ f x) (h0 : 0 < f 0) (hfi : IntegrableOn f (Ioi (0 : ℝ))) :
    0 < ∫ x in Ioi (0 : ℝ), f x := by
  have hnear : f ⁻¹' Ioi (f 0 / 2) ∈ 𝓝[>] (0 : ℝ) :=
    mem_nhdsWithin_of_mem_nhds
      (hf.continuousAt (Ioi_mem_nhds (half_lt_self h0)))
  obtain ⟨δ, hδ, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hnear
  have hsupp : Ioo (0 : ℝ) δ ⊆ Function.support f := by
    intro x hx
    have hx' : f 0 / 2 < f x := hsub hx
    exact (lt_trans (half_pos h0) hx').ne'
  apply (integral_pos_iff_support_of_nonneg hnonneg hfi).2
  have hvol : 0 < volume (Ioo (0 : ℝ) δ) := by
    rw [Real.volume_Ioo, sub_zero, ENNReal.ofReal_pos]
    exact hδ
  have hrestrict : (volume.restrict (Ioi (0 : ℝ))) (Ioo 0 δ) = volume (Ioo 0 δ) := by
    rw [Measure.restrict_apply measurableSet_Ioo, inter_eq_left.mpr Ioo_subset_Ioi_self]
  rw [← hrestrict] at hvol
  exact hvol.trans_le (measure_mono hsupp)

private theorem airyGramKernel_zero_pos (h_airyAi_zero_pos : 0 < airyAi 0) :
    0 < airyGramKernel 0 0 := by
  rw [airyGramKernel_diag_eq_sq_Ioi]
  exact airy_halfLine_integral_pos (contDiff_airyAi.continuous.pow 2)
    (fun x => sq_nonneg (airyAi x)) (pow_pos h_airyAi_zero_pos 2) (integrableOn_airyAi_sq_Ioi 0)

theorem airyTrace_zero_pos_of_inputs (h_airyAi_zero_pos : 0 < airyAi 0) :
    0 < airyTrace 0 :=
  airy_halfLine_integral_pos continuous_airyGramKernel_diag airyGramKernel_diag_nonneg
    (airyGramKernel_zero_pos h_airyAi_zero_pos) (integrableOn_airyGramKernel_diag 0)

private theorem airyGramKernel_zero_le_diag {x : ℝ} (hx : x ≤ 0) :
    airyGramKernel 0 0 ≤ airyGramKernel x x := by
  rw [airyGramKernel_diag_eq_sq_Ioi, airyGramKernel_diag_eq_sq_Ioi]
  exact setIntegral_mono_set (integrableOn_airyAi_sq_Ioi x)
    (Eventually.of_forall fun v => sq_nonneg (airyAi v))
    (Eventually.of_forall fun _ hv => hx.trans_lt hv)

theorem airyTrace_linear_lower_of_inputs (h_airyAi_zero_pos : 0 < airyAi 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ s : ℝ, s ≤ 0 → c * (-s) ≤ airyTrace s := by
  refine ⟨airyGramKernel 0 0, airyGramKernel_zero_pos h_airyAi_zero_pos, fun s hs => ?_⟩
  have hsub : Ioc s 0 ⊆ Ioi s := Ioc_subset_Ioi_self
  have hconst : IntegrableOn (fun _ : ℝ => airyGramKernel 0 0) (Ioc s 0) := by
    exact integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
  calc
    airyGramKernel 0 0 * (-s) = ∫ _ in Ioc s 0, airyGramKernel 0 0 := by
      rw [setIntegral_const, measureReal_def, Real.volume_Ioc, zero_sub,
        ENNReal.toReal_ofReal (neg_nonneg.mpr hs), smul_eq_mul, mul_comm]
    _ ≤ ∫ x in Ioc s 0, airyGramKernel x x :=
      setIntegral_mono_on hconst ((integrableOn_airyGramKernel_diag s).mono_set hsub)
        measurableSet_Ioc (fun _ hx => airyGramKernel_zero_le_diag hx.2)
    _ ≤ airyTrace s :=
      setIntegral_mono_set (integrableOn_airyGramKernel_diag s)
        (Eventually.of_forall airyGramKernel_diag_nonneg) (Eventually.of_forall hsub)

end KPZDirectedLandscape.Airy
