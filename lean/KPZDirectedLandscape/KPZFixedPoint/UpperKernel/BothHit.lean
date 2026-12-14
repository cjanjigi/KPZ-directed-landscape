module

public import KPZDirectedLandscape.KPZFixedPoint.UpperKernel.AnchorWeights
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! The both-hit product uses the unweighted mass of one factor and the uniform bound of the other. -/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace KPZDirectedLandscape.KPZFixedPoint

private theorem upperKernel_unweighted_mass {f : ℝ → ℝ} (hf : Measurable f)
    {c : ℝ} (hc : 0 ≤ c) (hpoint : ∀ z, ‖f z‖ ≤ c * min 1 (Real.exp z))
    (hweight : Integrable (fun z => Real.exp z * ‖f z‖))
    (hmass : (∫ z, Real.exp z * ‖f z‖) ≤ c) :
    Integrable (fun z => ‖f z‖) ∧ (∫ z, ‖f z‖) ≤ 2 * c := by
  let g := (Iic (0 : ℝ)).indicator Real.exp
  have hg : Integrable g :=
    (integrable_indicator_iff measurableSet_Iic).mpr (integrableOn_exp_Iic 0)
  have hmajor : Integrable (fun z => c * g z + Real.exp z * ‖f z‖) :=
    (hg.const_mul c).add hweight
  have hbound (z : ℝ) : ‖f z‖ ≤ c * g z + Real.exp z * ‖f z‖ := by
    rcases le_or_gt z 0 with hz | hz
    · simp only [g, indicator_of_mem (show z ∈ Iic (0 : ℝ) from hz)]
      exact ((hpoint z).trans (mul_le_mul_of_nonneg_left (min_le_right _ _) hc)).trans
        (le_add_of_nonneg_right (by positivity))
    · simp only [g, indicator_of_notMem (show z ∉ Iic (0 : ℝ) from not_le.mpr hz),
        mul_zero, zero_add]
      exact le_mul_of_one_le_left (norm_nonneg _) (Real.one_le_exp hz.le)
  have hi : Integrable (fun z => ‖f z‖) :=
    hmajor.mono' hf.norm.aestronglyMeasurable (ae_of_all _ fun z => by
      rw [Real.norm_of_nonneg (norm_nonneg _)]
      exact hbound z)
  refine ⟨hi, (integral_mono hi hmajor hbound).trans ?_⟩
  rw [integral_add (hg.const_mul c) hweight, integral_const_mul]
  have hgi : (∫ z, g z) = 1 := by
    dsimp only [g]
    rw [integral_indicator measurableSet_Iic, integral_exp_Iic_zero]
  rw [hgi, mul_one]
  linarith only [hmass]

/-- Comparison with an integrable majorant gives absolute integrability and a mass bound. -/
theorem upperKernel_integral_norm_le {f g : ℝ → ℝ} (hf : Measurable f) (hg : Integrable g)
    (hbound : ∀ z, ‖f z‖ ≤ g z) :
    Integrable f ∧ (∫ z, ‖f z‖) ≤ ∫ z, g z := by
  have hi := hg.mono' hf.aestronglyMeasurable (ae_of_all _ hbound)
  exact ⟨hi, integral_mono hi.norm hg hbound⟩

/-- The both-hit term costs at most twice the product of the two first-hit constants. -/
theorem upperKernel_bothHit_mass {f g : ℝ → ℝ} (hf : Measurable f) (hg : Measurable g)
    {c d : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hpoint : ∀ z, ‖f z‖ ≤ c * min 1 (Real.exp z))
    (hweight : Integrable (fun z => Real.exp z * ‖f z‖))
    (hmass : (∫ z, Real.exp z * ‖f z‖) ≤ c)
    (hunif : ∀ z, ‖g z‖ ≤ d) :
    Integrable (fun z => f z * g z) ∧
      (∫ z, ‖f z * g z‖) ≤ d * (2 * c) := by
  obtain ⟨hi, hb⟩ := upperKernel_unweighted_mass hf hc hpoint hweight hmass
  obtain ⟨hp, hpb⟩ := upperKernel_integral_norm_le (hf.mul hg) (hi.const_mul d) (fun z => by
    change ‖f z * g z‖ ≤ d * ‖f z‖
    rw [norm_mul, mul_comm d]
    exact mul_le_mul_of_nonneg_left (hunif z) (norm_nonneg _))
  refine ⟨hp, hpb.trans ?_⟩
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left hb hd

end KPZDirectedLandscape.KPZFixedPoint
