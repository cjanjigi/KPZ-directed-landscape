module

public import KPZDirectedLandscape.KPZFixedPoint.Graph.GraphExhaustion

/-! Any real limit of the finite CDFs along a dense graph exhaustion equals the profile CDF. -/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace KPZDirectedLandscape.KPZFixedPoint

/-- Identify the analytic dense limit of the finite CDFs with the graph infimum. -/
theorem profileCdf_eq_of_graphWedge_tendsto_of_inputs
    (h_mqrCdf_le_of_wedgeValue_le :
      ∀ {m : ℕ} (f g : FiniteWedge) (r : TASEP.Positive)
        (ξ : Fin m → ℝ) (hξ : StrictMono ξ) (b : Fin m → ℝ),
        (∀ x, wedgeValue f x ≤ wedgeValue g x) →
          mqrCdf g r ξ hξ b ≤ mqrCdf f r ξ hξ b)
    {m : ℕ} (h : ParabolicProfile) (r : TASEP.Positive)
    (ξ : Fin m → ℝ) (hξ : StrictMono ξ) (b : Fin m → ℝ)
    (s : ℕ → Finset ℝ) (hs : ∀ n, (s n).Nonempty) (hm : Monotone s)
    (hd : Dense (⋃ n, (s n : Set ℝ))) {L : ℝ}
    (hL : Tendsto (fun n => mqrCdf (graphWedge h.val (s n) (hs n)) r ξ hξ b) atTop (𝓝 L)) :
    profileCdf h r ξ hξ b = L :=
  tendsto_nhds_unique
    (tendsto_graphWedge_profileCdf_of_inputs h_mqrCdf_le_of_wedgeValue_le h r ξ hξ b s hs hm hd) hL

end KPZDirectedLandscape.KPZFixedPoint
