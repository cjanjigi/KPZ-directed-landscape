module

public import KPZDirectedLandscape.KPZFixedPoint.SingleWedge.SingleNormalization
import KPZDirectedLandscape.Airy.CDF.Unconditional

/-!
The zero wedge has a proper left endpoint. Its value at its initial height
is strictly below one, which supplies the counterexample at the equality
threshold in the printed inversion formula.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace KPZDirectedLandscape.KPZFixedPoint

theorem mqrCdfOne_zeroWedge_tendsto_atBot :
    Tendsto (mqrCdfOne (singleWedge 0 0) ⟨1, zero_lt_one⟩ 0) atBot (𝓝 0) := by
  simpa only [funext mqrCdfOne_zeroWedge_eq_tracyWidomGUE] using
    Airy.tendsto_tracyWidomGUE_atBot

theorem mqrCdfOne_zeroWedge_at_height_lt_one :
    mqrCdfOne (singleWedge 0 0) ⟨1, zero_lt_one⟩ 0 0 < 1 := by
  rw [mqrCdfOne_zeroWedge_eq_tracyWidomGUE]
  exact Airy.tracyWidomGUE_zero_lt_one

end KPZDirectedLandscape.KPZFixedPoint

end
