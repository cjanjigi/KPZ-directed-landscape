module

public import KPZDirectedLandscape.KPZFixedPoint.Order.CdfOrder
import KPZDirectedLandscape.KPZFixedPoint.Representation.FiniteWedgeCdf

/-! Order and maximum bounds for the finite-wedge MQR CDF. -/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace KPZDirectedLandscape.KPZFixedPoint

theorem mqrCdf_le_of_wedgeValue_le {m : ℕ} (f g : FiniteWedge) (r : TASEP.Positive)
    (ξ : Fin m → ℝ) (hξ : StrictMono ξ) (b : Fin m → ℝ)
    (hfg : ∀ x, wedgeValue f x ≤ wedgeValue g x) :
    mqrCdf g r ξ hξ b ≤ mqrCdf f r ξ hξ b :=
  mqrCdf_le_of_wedgeValue_le_of_inputs @tendsto_packedCdf_mqrCdf f g r ξ hξ b hfg

theorem mqrCdf_max_wedge_bounds {m : ℕ} (f g h : FiniteWedge) (r : TASEP.Positive)
    (ξ : Fin m → ℝ) (hξ : StrictMono ξ) (b : Fin m → ℝ)
    (hh : ∀ x, wedgeValue h x = max (wedgeValue f x) (wedgeValue g x)) :
    max 0 (mqrCdf f r ξ hξ b + mqrCdf g r ξ hξ b - 1) ≤ mqrCdf h r ξ hξ b ∧
      mqrCdf h r ξ hξ b ≤ min (mqrCdf f r ξ hξ b) (mqrCdf g r ξ hξ b) :=
  mqrCdf_max_wedge_bounds_of_inputs @tendsto_packedCdf_mqrCdf f g h r ξ hξ b hh

end KPZDirectedLandscape.KPZFixedPoint
