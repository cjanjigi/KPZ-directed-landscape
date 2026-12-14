module

public import KPZDirectedLandscape.KPZFixedPoint.Graph.GraphExhaustion
import KPZDirectedLandscape.KPZFixedPoint.Order.FiniteWedgeBounds

/-! The finite CDFs along a dense graph exhaustion converge to the profile CDF. -/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace KPZDirectedLandscape.KPZFixedPoint

/-- Increasing finite restrictions with dense union converge in CDF to the profile infimum. -/
theorem tendsto_graphWedge_profileCdf {m : ℕ} (h : ParabolicProfile) (r : TASEP.Positive)
    (ξ : Fin m → ℝ) (hξ : StrictMono ξ) (b : Fin m → ℝ) (s : ℕ → Finset ℝ)
    (hs : ∀ n, (s n).Nonempty) (hm : Monotone s)
    (hd : Dense (⋃ n, (s n : Set ℝ))) :
    Tendsto (fun n => mqrCdf (graphWedge h.val (s n) (hs n)) r ξ hξ b) atTop
      (𝓝 (profileCdf h r ξ hξ b)) :=
  tendsto_graphWedge_profileCdf_of_inputs @mqrCdf_le_of_wedgeValue_le h r ξ hξ b s hs hm hd

end KPZDirectedLandscape.KPZFixedPoint
