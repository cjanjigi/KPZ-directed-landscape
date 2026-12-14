module

public import KPZDirectedLandscape.KPZFixedPoint.Scaling.ScaledSeries
import KPZDirectedLandscape.KPZFixedPoint.Recenter.Translation

/-! One-point scaling of the finite-wedge MQR CDF. -/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace KPZDirectedLandscape.KPZFixedPoint

/-- Normalize the observation site, time, and height threshold in the one-point MQR CDF. -/
theorem mqrCdfOne_rescale (q : TASEP.Positive) (h : FiniteWedge) (x a b : ℝ) :
    mqrCdfOne h ⟨q.val ^ 3, pow_pos q.property _⟩ x b =
      mqrCdfOne (rescaleWedge q x a h) ⟨1, zero_lt_one⟩ 0 ((b - a) / q.val) :=
  mqrCdfOne_rescale_of_inputs mqrCdf_translate q h x a b

end KPZDirectedLandscape.KPZFixedPoint
