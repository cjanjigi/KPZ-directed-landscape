module

public import KPZDirectedLandscape.Defs.Field
public import KPZDirectedLandscape.Frozen.Defs.EvolveWedge

import KPZDirectedLandscape.FieldProbability.Readouts.FiniteMax

/-!
# Continuity of finite-wedge observations

The finite maximum of the translated wedge-site slices gives the field readout
at finitely many spatial points in the landscape identification (ls:724–742).
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace KPZDirectedLandscape.KPZFixedPoint

/-- The spatial observations of an evolved finite wedge depend continuously on the field. -/
theorem continuous_evolveWedge_vector {m : ℕ} (h : FiniteWedge)
    (s t : ℝ) (hst : s < t) (ξ : Fin m → ℝ) :
    Continuous (fun K : Field => fun i => evolveWedge K h s t hst (ξ i)) := by
  let : Nonempty h.sites := by
    obtain ⟨x, hx⟩ := h.nonempty
    exact ⟨⟨x, hx⟩⟩
  let a (x : h.sites) : C(ℝ, R4up) :=
    ⟨fun y => ⟨(x, s, y, t), hst⟩, by fun_prop⟩
  have hmax := FieldProbability.continuous_finiteMaxSlice a h.height
  apply continuous_pi
  intro i
  have hi : Continuous (fun K : Field => FieldProbability.finiteMaxSlice a h.height K (ξ i)) :=
    (continuous_eval_const (ξ i)).comp hmax
  simpa only [FieldProbability.finiteMaxSlice, ContinuousMap.sup'_apply,
    ContinuousMap.add_apply, ContinuousMap.const_apply, ContinuousMap.comp_apply, a,
    ContinuousMap.coe_mk, Finset.univ_eq_attach, evolveWedge, fieldAt] using hi

end KPZDirectedLandscape.KPZFixedPoint

end
