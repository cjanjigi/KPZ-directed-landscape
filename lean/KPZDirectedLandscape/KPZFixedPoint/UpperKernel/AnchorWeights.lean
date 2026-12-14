module

public import KPZDirectedLandscape.KPZFixedPoint.UpperKernel.HitIntervals
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! Uniform pointwise and exponentially weighted first-hit bounds in the anchor height. -/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace KPZDirectedLandscape.KPZFixedPoint

theorem norm_hittingAiryKernel_unit_affine_le_of_inputs
    (h_airyKernel_unit_neg_eq : ∀ τ Z u : ℝ,
      airyKernel ⟨1, zero_lt_one⟩ (-τ) Z u =
        Real.exp (-(2 * τ ^ 3 / 3) + τ * (Z - u)) *
          airyKernel ⟨1, zero_lt_one⟩ 0 0 (u - Z + τ ^ 2))
    (h_norm_airyKernel_unit_zero_le : ∃ C : ℝ, 0 ≤ C ∧ ∀ z v : ℝ,
      ‖airyKernel ⟨1, zero_lt_one⟩ 0 z v‖ ≤ C * Real.exp (z - v))
    (L : ℝ) (hL : 0 ≤ L) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (h : FiniteWedge),
      (∀ y : h.sites, h.height y ≤ L * |y.val|) →
      ∀ (left : Bool) (u : ℝ), 0 ≤ u →
      (∀ z : ℝ, ‖hittingAiryKernel h left ⟨1, zero_lt_one⟩ 0 z u‖ ≤
        C * Real.exp (-u) * min 1 (Real.exp z)) ∧
      Integrable (fun z => Real.exp z * ‖hittingAiryKernel h left ⟨1, zero_lt_one⟩ 0 z u‖) ∧
      (∫ z, Real.exp z * ‖hittingAiryKernel h left ⟨1, zero_lt_one⟩ 0 z u‖) ≤
        C * Real.exp (-u) := by
  obtain ⟨B, hB, htilt⟩ := norm_upperKernel_hit_tilts h_airyKernel_unit_neg_eq
    h_norm_airyKernel_unit_zero_le L hL
  refine ⟨2 * B, by positivity, ?_⟩
  intro h hh left u hu
  let H (z : ℝ) := hittingAiryKernel h left ⟨1, zero_lt_one⟩ 0 z u
  let c := B * Real.exp (-u)
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hb (z b : ℝ) (h₁ : -2 ≤ b) (h₂ : b ≤ 1) :
      ‖H z‖ ≤ c * Real.exp (b * z) := htilt h hh left u hu z b h₁ h₂
  have hzero (z : ℝ) : ‖H z‖ ≤ c := by
    simpa only [zero_mul, Real.exp_zero, mul_one] using hb z 0 (by norm_num) (by norm_num)
  have hone (z : ℝ) : ‖H z‖ ≤ c * Real.exp z := by
    simpa only [one_mul] using hb z 1 (by norm_num) le_rfl
  let g₀ := (Iic (0 : ℝ)).indicator Real.exp
  let g₁ := (Ioi (0 : ℝ)).indicator (fun z => Real.exp (-z))
  have hg₀ : Integrable g₀ :=
    (integrable_indicator_iff measurableSet_Iic).mpr (integrableOn_exp_Iic 0)
  have hg₁ : Integrable g₁ :=
    (integrable_indicator_iff measurableSet_Ioi).mpr (integrableOn_exp_neg_Ioi 0)
  have hpoint (z : ℝ) : Real.exp z * ‖H z‖ ≤ c * (g₀ z + g₁ z) := by
    rcases le_or_gt z 0 with hz | hz
    · simp only [g₀, g₁, indicator_of_mem (show z ∈ Iic (0 : ℝ) from hz),
        indicator_of_notMem (show z ∉ Ioi (0 : ℝ) from not_lt.mpr hz), add_zero]
      exact (mul_le_mul_of_nonneg_left (hzero z) (Real.exp_nonneg _)).trans_eq (mul_comm _ _)
    · simp only [g₀, g₁, indicator_of_notMem (show z ∉ Iic (0 : ℝ) from not_le.mpr hz),
        indicator_of_mem (show z ∈ Ioi (0 : ℝ) from hz), zero_add]
      refine (mul_le_mul_of_nonneg_left (hb z (-2) le_rfl (by norm_num))
        (Real.exp_nonneg _)).trans_eq ?_
      rw [← mul_left_comm, ← Real.exp_add, show z + -2 * z = -z by ring]
  have hi : Integrable (fun z => Real.exp z * ‖H z‖) := by
    refine ((hg₀.add hg₁).const_mul c).mono'
      (Real.continuous_exp.measurable.mul (measurable_mqrHittingAiryKernel h left
        ⟨1, zero_lt_one⟩ 0 u).norm).aestronglyMeasurable (ae_of_all _ fun z => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_nonneg _) (norm_nonneg _))]
    exact hpoint z
  refine ⟨fun z => ?_, hi, ?_⟩
  · have hmin : 0 ≤ min 1 (Real.exp z) := le_min zero_le_one (Real.exp_nonneg _)
    change ‖H z‖ ≤ _
    calc
      _ ≤ c * min 1 (Real.exp z) := by
        rw [mul_min_of_nonneg _ _ hc, le_min_iff, mul_one]
        exact ⟨hzero z, hone z⟩
      _ ≤ (2 * B) * Real.exp (-u) * min 1 (Real.exp z) := by
        apply mul_le_mul_of_nonneg_right _ hmin
        change B * Real.exp (-u) ≤ (2 * B) * Real.exp (-u)
        nlinarith only [hc]
  · change (∫ z, Real.exp z * ‖H z‖) ≤ _
    refine (integral_mono hi ((hg₀.add hg₁).const_mul c) hpoint).trans_eq ?_
    change (∫ z, c * (g₀ z + g₁ z)) = _
    rw [integral_const_mul, integral_add hg₀ hg₁]
    dsimp only [g₀, g₁, c]
    rw [integral_indicator measurableSet_Iic, integral_indicator measurableSet_Ioi,
      integral_exp_Iic_zero, integral_exp_neg_Ioi_zero]
    ring

end KPZDirectedLandscape.KPZFixedPoint
