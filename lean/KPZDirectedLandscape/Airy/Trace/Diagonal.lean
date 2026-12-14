module

public import KPZDirectedLandscape.Airy.Gram.Kernel
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Group.Measure

/-!
The Airy trace is the integral of the Gram kernel diagonal on a half-line.
The diagonal has both a shifted square integral and a square integral over
the half-line beginning at the diagonal argument.
-/

public section

namespace KPZDirectedLandscape.Airy

open Filter MeasureTheory Set
open scoped BigOperators ENNReal Topology

theorem continuous_airyGramKernel_diag : Continuous (fun x => airyGramKernel x x) :=
  continuous_airyGramKernel.comp (continuous_id.prodMk continuous_id)

theorem norm_airyGramKernel_diag_le_exp : ∃ C : ℝ, 0 < C ∧
    ∀ x : ℝ, ‖airyGramKernel x x‖ ≤ C * Real.exp (-2 * x) := by
  obtain ⟨C, hC, hK⟩ := norm_airyGramKernel_le_exp
  refine ⟨C, hC, fun x => ?_⟩
  rw [show -2 * x = -x + -x by ring, Real.exp_add, ← mul_assoc]
  exact hK x x

theorem integrableOn_airyGramKernel_diag (s : ℝ) :
    IntegrableOn (fun x => airyGramKernel x x) (Ioi s) := by
  obtain ⟨C, _, hK⟩ := norm_airyGramKernel_diag_le_exp
  exact ((integrableOn_exp_mul_Ioi (a := -2) (by norm_num) s).const_mul C).mono'
    continuous_airyGramKernel_diag.aestronglyMeasurable (Eventually.of_forall hK)

/-- The diagonal integral of the Airy Gram kernel compressed to a half-line. -/
@[expose] noncomputable def airyTrace (s : ℝ) : ℝ := ∫ x in Ioi s, airyGramKernel x x

private theorem airyGramKernel_diag_eq_shifted_sq (x : ℝ) :
    airyGramKernel x x = ∫ u in Ioi (0 : ℝ), (airyAi (x + u)) ^ 2 := by
  simp only [airyGramKernel, pow_two]

theorem airyTrace_eq_sq_integral (s : ℝ) :
    airyTrace s = ∫ x in Ioi s, ∫ u in Ioi (0 : ℝ), (airyAi (x + u)) ^ 2 := by
  simp only [airyTrace, airyGramKernel_diag_eq_shifted_sq]

theorem airyGramKernel_diag_nonneg (x : ℝ) : 0 ≤ airyGramKernel x x := by
  rw [airyGramKernel_diag_eq_shifted_sq]
  exact integral_nonneg fun u => sq_nonneg (airyAi (x + u))

theorem airyTrace_nonneg (s : ℝ) : 0 ≤ airyTrace s :=
  integral_nonneg airyGramKernel_diag_nonneg

private theorem airy_square_indicator_translate (x : ℝ) :
    (Ioi x).indicator (fun v => (airyAi v) ^ 2) ∘ (· + x) =
      (Ioi (0 : ℝ)).indicator (fun u => (airyAi (x + u)) ^ 2) := by
  ext u
  by_cases hu : 0 < u
  · rw [Function.comp_apply, indicator_of_mem (show u + x ∈ Ioi x from lt_add_of_pos_left x hu),
      indicator_of_mem (show u ∈ Ioi (0 : ℝ) from hu), add_comm u x]
  · rw [Function.comp_apply,
      indicator_of_notMem (show u + x ∉ Ioi x from fun h => hu ((lt_add_iff_pos_left x).mp h)),
      indicator_of_notMem (show u ∉ Ioi (0 : ℝ) from hu)]

theorem integrableOn_airyAi_sq_Ioi (x : ℝ) :
    IntegrableOn (fun v => (airyAi v) ^ 2) (Ioi x) := by
  have hshift : IntegrableOn (fun u => (airyAi (x + u)) ^ 2) (Ioi (0 : ℝ)) := by
    simpa only [pow_two] using integrableOn_airyAi_mul x x
  rw [← integrable_indicator_iff measurableSet_Ioi] at hshift ⊢
  rw [← airy_square_indicator_translate] at hshift
  exact ((measurePreserving_add_right volume x).integrable_comp_emb
    (MeasurableEquiv.addRight x).measurableEmbedding).mp hshift

theorem airyGramKernel_diag_eq_sq_Ioi (x : ℝ) :
    airyGramKernel x x = ∫ v in Ioi x, (airyAi v) ^ 2 := by
  rw [airyGramKernel_diag_eq_shifted_sq, ← integral_indicator measurableSet_Ioi,
    ← integral_indicator measurableSet_Ioi]
  have hshift := (measurePreserving_add_right volume x).integral_comp'
    (f := MeasurableEquiv.addRight x) ((Ioi x).indicator (fun v => (airyAi v) ^ 2))
  change (∫ u, ((Ioi x).indicator (fun v => (airyAi v) ^ 2) ∘ (· + x)) u) = _ at hshift
  rwa [airy_square_indicator_translate] at hshift

end KPZDirectedLandscape.Airy
