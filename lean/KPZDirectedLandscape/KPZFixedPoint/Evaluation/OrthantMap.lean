module

public import KPZDirectedLandscape.KPZFixedPoint.Evaluation.WedgeReadout

import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

/-!
# Pushforward of finite-wedge orthants

The coordinate inequalities defining the field event are the preimage of a
closed lower orthant under the finite observation map.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace KPZDirectedLandscape.KPZFixedPoint

/-- The real mass of the field event equals the real mass of the observation orthant. -/
theorem measureReal_evolveWedge_le_eq_map {m : ℕ} (μ : FieldLaw) (h : FiniteWedge)
    (s t : ℝ) (hst : s < t) (ξ b : Fin m → ℝ) :
    (μ : Measure Field).real {K | ∀ i, evolveWedge K h s t hst (ξ i) ≤ b i} =
      ((μ : Measure Field).map (fun K => fun i => evolveWedge K h s t hst (ξ i))).real (Iic b) := by
  let f (K : Field) (i : Fin m) := evolveWedge K h s t hst (ξ i)
  have hf : Continuous f := continuous_evolveWedge_vector h s t hst ξ
  have hpre : f ⁻¹' Iic b = {K | ∀ i, evolveWedge K h s t hst (ξ i) ≤ b i} := rfl
  change _ = ((μ : Measure Field).map f).real (Iic b)
  rw [← hpre, measureReal_def, measureReal_def,
    Measure.map_apply_of_aemeasurable hf.measurable.aemeasurable measurableSet_Iic]

end KPZDirectedLandscape.KPZFixedPoint

end
