-- Adapted from cjanjigi/KPZ (Chris Janjigian), PathLaws/Markov/Provider/StrongMarkov.lean at commit 83ea996.
module

public import KPZDirectedLandscape.Brownian.Stop.CappedHit

import KPZDirectedLandscape.FieldProbability.Evaluation.LawExt
import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop
import Mathlib.Probability.BrownianMotion.Basic

/-! Measurability of the post-stop path and its law at deterministic times. -/

public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace KPZDirectedLandscape.Brownian

/-- The relative path after a finite stopping time. -/
@[expose] def postStopIncrementPath (τ : C(ℝ≥0, ℝ) → ℝ≥0) (f : C(ℝ≥0, ℝ)) : C(ℝ≥0, ℝ) :=
  ⟨fun t => f (τ f + t) - f (τ f),
    (f.continuous.comp (continuous_const.add continuous_id)).sub continuous_const⟩

theorem measurable_postStopIncrementPath {τ : C(ℝ≥0, ℝ) → ℝ≥0}
    (hτ : IsStoppingTime brownianNaturalFiltration (fun f => (τ f : WithTop ℝ≥0))) :
    Measurable (postStopIncrementPath τ) := by
  have hm : Measurable τ := (WithTop.measurable_untopD 0).comp hτ.measurable'
  refine ContinuousMap.measurable_iff_eval.2 fun t => ?_
  exact (continuous_eval.measurable.comp (measurable_id.prodMk (hm.add_const t))).sub
    (continuous_eval.measurable.comp (measurable_id.prodMk hm))

private theorem postStopIncrementPath_const_law {W : ProbabilityMeasure C(ℝ≥0, ℝ)}
    (hW : IsBrownianReal (fun t f => f t) (W : Measure C(ℝ≥0, ℝ))) (s : ℝ≥0) :
    HasLaw (postStopIncrementPath (fun _ => s)) (W : Measure C(ℝ≥0, ℝ))
      (W : Measure C(ℝ≥0, ℝ)) := by
  classical
  have hm := measurable_postStopIncrementPath (isStoppingTime_const brownianNaturalFiltration s)
  refine ⟨hm.aemeasurable, ?_⟩
  let W' := W.map (postStopIncrementPath (fun _ => s))
  have hW' : W' = W := by
    apply FieldProbability.eq_of_fieldMarginal_eq_on_dense (D := univ) dense_univ
    intro m a
    let x : Fin m → ℝ≥0 := fun i => a i
    let I := Finset.univ.image x
    let eval : C(ℝ≥0, ℝ) → (Fin m → ℝ) := fun f i => f (x i)
    let reorder : (I → ℝ) → (Fin m → ℝ) := fun v i =>
      v ⟨x i, Finset.mem_image_of_mem x (Finset.mem_univ i)⟩
    have hr : Measurable reorder := Measurable.of_eval fun _ => measurable_pi_apply _
    have h₀ := (hasLaw_map (P := BrownianReal.projectiveFamily I) hr.aemeasurable).comp
      (hW.toIsPreBrownianReal.hasLaw I)
    have h₁ := (hasLaw_map (P := BrownianReal.projectiveFamily I) hr.aemeasurable).comp
      ((hW.toIsPreBrownianReal.shift s).hasLaw I)
    apply ProbabilityMeasure.toMeasure_injective
    rw [FieldProbability.toMeasure_fieldMarginal, FieldProbability.toMeasure_fieldMarginal]
    change (W' : Measure C(ℝ≥0, ℝ)).map eval = (W : Measure C(ℝ≥0, ℝ)).map eval
    rw [ProbabilityMeasure.toMeasure_map, Measure.map_map
      (FieldProbability.measurable_fieldMarginal_eval x) hm]
    exact h₁.map_eq.trans h₀.map_eq.symm
  exact (W.toMeasure_map (f := postStopIncrementPath (fun _ => s))).symm.trans (congrArg ProbabilityMeasure.toMeasure hW')

private theorem postStopIncrementPath_const_indep {W : ProbabilityMeasure C(ℝ≥0, ℝ)}
    (hW : IsBrownianReal (fun t f => f t) (W : Measure C(ℝ≥0, ℝ))) (s : ℝ≥0) :
    Indep (brownianNaturalFiltration s)
      (MeasurableSpace.comap (postStopIncrementPath (fun _ => s)) inferInstance)
      (W : Measure C(ℝ≥0, ℝ)) := by
  rw [brownianNaturalFiltration, Filtration.natural_eq_comap]
  have hc : MeasurableSpace.comap (postStopIncrementPath (fun _ => s)) inferInstance =
      MeasurableSpace.comap (fun (f : C(ℝ≥0, ℝ)) (t : ℝ≥0) => f (s + t) - f s) inferInstance := by
    rw [ContinuousMap.measurableSpace_eq_iSup_comap_eval, MeasurableSpace.comap_iSup,
      MeasurableSpace.comap_process_pi (fun (t : ℝ≥0) (f : C(ℝ≥0, ℝ)) => f (s + t) - f s)]
    simp only [MeasurableSpace.comap_comp]
    rfl
  rw [hc]
  exact Indep.symm (hW.toIsPreBrownianReal.indepFun_shift s)

end KPZDirectedLandscape.Brownian
