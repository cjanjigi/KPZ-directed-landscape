module

public import KPZDirectedLandscape.Frozen.Defs.MqrCdf
public import KPZDirectedLandscape.KPZFixedPoint.Order.GlobalRounding
public import Mathlib.MeasureTheory.Measure.Real
import KPZDirectedLandscape.KPZFixedPoint.WeakLaw.UniqueLaw
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

/-!
# Subprobability laws of threshold sections

Restrict the joint law to the thresholds at every other coordinate.
The pushforward by evaluation at the chosen coordinate represents its section.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace KPZDirectedLandscape.KPZFixedPoint

theorem mqrCdf_threshold_section_of_inputs
    (h_mqrCdf_le_of_wedgeValue_le :
      ∀ {m : ℕ} (f g : FiniteWedge) (r : TASEP.Positive)
        (ξ : Fin m → ℝ) (hξ : StrictMono ξ) (b : Fin m → ℝ)
        (_hfg : ∀ x, wedgeValue f x ≤ wedgeValue g x),
        mqrCdf g r ξ hξ b ≤ mqrCdf f r ξ hξ b)
    {m : ℕ} (h : FiniteWedge) (r : TASEP.Positive)
    (ξ : Fin m → ℝ) (hξ : StrictMono ξ) (b : Fin m → ℝ) (i : Fin m) :
    ∃ ν : Measure ℝ, ν univ ≤ 1 ∧
      ∀ a : ℝ, ν.real (Iic a) = mqrCdf h r ξ hξ (Function.update b i a) := by
  obtain ⟨μ, hμ, _⟩ := existsUnique_mqrCdf_law_of_inputs h_mqrCdf_le_of_wedgeValue_le h r ξ hξ
  let A : Set (Fin m → ℝ) := {y | ∀ j, j ≠ i → y j ≤ b j}
  let e (y : Fin m → ℝ) := y i
  have he : Measurable e := measurable_pi_apply i
  let ρ := (μ : Measure (Fin m → ℝ)).restrict A
  refine ⟨ρ.map e, ?_, fun a => ?_⟩
  · rw [Measure.map_apply_of_aemeasurable he.aemeasurable MeasurableSet.univ, preimage_univ,
      show ρ univ = (μ : Measure (Fin m → ℝ)) A from Measure.restrict_apply_univ A]
    simpa only [measure_univ] using (measure_mono (μ := (μ : Measure (Fin m → ℝ)))
      (subset_univ A))
  · have hA : e ⁻¹' Iic a ∩ A = Iic (Function.update b i a) := by
      ext y
      change (y i ≤ a ∧ ∀ j, j ≠ i → y j ≤ b j) ↔ y ≤ Function.update b i a
      constructor
      · rintro ⟨hi, hj⟩ j
        by_cases hji : j = i
        · subst j
          simpa only [Function.update_self] using hi
        · simpa only [Function.update_of_ne hji] using hj j hji
      · intro hy
        refine ⟨?_, fun j hji => ?_⟩
        · simpa only [Function.update_self] using hy i
        · simpa only [Function.update_of_ne hji] using hy j
    rw [map_measureReal_apply_of_aemeasurable he.aemeasurable measurableSet_Iic]
    change ((μ : Measure (Fin m → ℝ)).restrict A).real (e ⁻¹' Iic a) = _
    rw [measureReal_restrict_apply (he measurableSet_Iic), hA]
    exact hμ _

end KPZDirectedLandscape.KPZFixedPoint
