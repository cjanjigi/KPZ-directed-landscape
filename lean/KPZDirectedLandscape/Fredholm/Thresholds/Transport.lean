module

public import KPZDirectedLandscape.Fredholm.Thresholds.Measure
public import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Transport of Fredholm tuple measures

The coordinatewise inclusion transports the finite product on the tagged subtype to the
finite product of ambient restricted measures in landscape.tex lines 685–691.
At order zero both products give the empty tuple mass one by `Measure.pi_empty_univ`.
-/

public section

open MeasureTheory

namespace KPZDirectedLandscape.Fredholm

theorem measurePreserving_thresholdVal_pi {m : ℕ} (b : Fin m → ℝ) (k : ℕ) :
    MeasurePreserving (fun z : Fin k → ThresholdPoint b => fun i => (z i).val)
      (Measure.pi fun _ : Fin k => thresholdMeasure b)
      (Measure.pi fun _ : Fin k => (Measure.count.prod volume).restrict (thresholdSet b)) := by
  have hval : Measurable (Subtype.val : ThresholdPoint b → Fin m × ℝ) := measurable_subtype_coe
  have hmap : ∀ _ : Fin k, SigmaFinite ((thresholdMeasure b).map Subtype.val) :=
    fun _ => map_thresholdMeasure b ▸ sigmaFinite_fredholmMeasure b
  refine ⟨Measurable.of_eval (fun i => hval.comp (measurable_pi_apply i)), ?_⟩
  rw [Measure.pi_map_pi (hμ := hmap) (fun _ => hval.aemeasurable)]
  simp only [map_thresholdMeasure]

end KPZDirectedLandscape.Fredholm
