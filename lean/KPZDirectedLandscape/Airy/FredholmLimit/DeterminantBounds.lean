module

public import KPZDirectedLandscape.Airy.Admissible.AiryFredholm
public import KPZDirectedLandscape.Airy.Trace.Diagonal
import KPZDirectedLandscape.Airy.FredholmLimit.GridConvergence
import KPZDirectedLandscape.Airy.CellCompression.Determinant
import KPZDirectedLandscape.Airy.MatrixBounds.SpectralBounds
import Mathlib.Topology.Order.OrderClosed

/-!
The trace squeeze and threshold monotonicity of the Tracy–Widom gap determinant
follow by taking limits of the corresponding finite compression inequalities.
-/

public section

open Filter MeasureTheory Set
open scoped BigOperators ENNReal Topology

namespace KPZDirectedLandscape.Airy

/-- Linear and exponential trace bounds for the Airy gap determinant. -/
theorem tracyWidomGUE_trace_bounds (s : ℝ) :
    max 0 (1 - airyTrace s) ≤ tracyWidomGUE s ∧
      tracyWidomGUE s ≤ Real.exp (-airyTrace s) := by
  let P := airyRefiningGrid (le_refl s)
  let A := fun k => ∫ x in Ioi s, airyCellKernel (P k) x x
  let D := fun k => Fredholm.detOneSub (airyCellFredholmKernel (P k) s)
  have hA : Tendsto A atTop (𝓝 (airyTrace s)) := tendsto_airyRefiningGrid_trace (le_refl s)
  have hD : Tendsto D atTop (𝓝 (tracyWidomGUE s)) :=
    tendsto_airyRefiningGrid_det (le_refl s) (le_refl s)
  have hfinite (k : ℕ) : max 0 (1 - A k) ≤ D k ∧ D k ≤ Real.exp (-A k) := by
    obtain ⟨hM, h1M⟩ := airyCellMatrix_posSemidef (P k)
    dsimp only [A, D]
    rw [(integral_airyCellKernel_diag (P k)).2, detOneSub_airyCellFredholmKernel]
    exact det_one_sub_trace_bounds (airyCellMatrix (P k)) hM h1M
  have hlower : Tendsto (fun k => max 0 (1 - A k)) atTop (𝓝 (max 0 (1 - airyTrace s))) :=
    (tendsto_const_nhds (x := (0 : ℝ))).max ((tendsto_const_nhds (x := (1 : ℝ))).sub hA)
  have hupper : Tendsto (fun k => Real.exp (-A k)) atTop (𝓝 (Real.exp (-airyTrace s))) :=
    Real.continuous_exp.continuousAt.tendsto.comp hA.neg
  exact ⟨le_of_tendsto_of_tendsto' hlower hD (fun k => (hfinite k).1),
    le_of_tendsto_of_tendsto' hD hupper (fun k => (hfinite k).2)⟩

/-- The Airy gap determinant is nondecreasing in its threshold. -/
theorem tracyWidomGUE_le_of_le {s t : ℝ} (hst : s ≤ t) :
    tracyWidomGUE s ≤ tracyWidomGUE t :=
  le_of_tendsto_of_tendsto' (tendsto_airyRefiningGrid_det hst (le_refl s))
    (tendsto_airyRefiningGrid_det hst hst) fun k =>
      detOneSub_airyCellFredholmKernel_le_of_aligned (airyRefiningGrid hst k)
        (airyRefiningGrid_aligned hst k)

end KPZDirectedLandscape.Airy
