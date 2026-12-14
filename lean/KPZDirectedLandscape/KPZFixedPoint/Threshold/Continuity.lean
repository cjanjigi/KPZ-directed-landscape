module

public import KPZDirectedLandscape.Frozen.Defs.MqrCdf
public import KPZDirectedLandscape.TASEP.Pack.Wedge
import KPZDirectedLandscape.KPZFixedPoint.Domains.Admissibility
import KPZDirectedLandscape.KPZFixedPoint.Domains.CommonEnvelope
import KPZDirectedLandscape.KPZFixedPoint.Threshold.ContinuousSeries

/-! Joint continuity of the MQR CDF in the finite threshold vector. -/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace KPZDirectedLandscape.KPZFixedPoint

theorem continuous_mqrCdf_thresholds {m : ℕ} (h : FiniteWedge) (r : TASEP.Positive)
    (ξ : Fin m → ℝ) (hξ : StrictMono ξ) :
    Continuous (mqrCdf h r ξ hξ) :=
  continuous_mqrCdf_thresholds_of_inputs exists_mqrExtendedKernel_common_envelope
    isAdmissible_mqrExtendedKernel h r ξ hξ

end KPZDirectedLandscape.KPZFixedPoint
