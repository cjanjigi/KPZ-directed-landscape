module

public import KPZDirectedLandscape.KPZFixedPoint.SingleWedge.OffSite
public import KPZDirectedLandscape.KPZFixedPoint.WalkClt.GeometricLaw
import KPZDirectedLandscape.KPZFixedPoint.Order.FiniteWedgeBounds
import KPZDirectedLandscape.KPZFixedPoint.SingleWedge.Endpoints
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Singleton domination and the left endpoint for a strict below-height threshold. -/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace KPZDirectedLandscape.KPZFixedPoint

theorem inversion_inverseCubeRoot_tendsto_atTop :
    Tendsto (fun r : TASEP.Positive => r.val ^ (-(1 / 3) : ℝ)) positiveAtZero atTop :=
  (tendsto_rpow_neg_nhdsGT_zero (by norm_num : (-(1 / 3) : ℝ) < 0)).comp
    (show Tendsto (Subtype.val : TASEP.Positive → ℝ) positiveAtZero (𝓝[>] 0) from
      tendsto_comap)

theorem inversion_mqrCdfOne_le_singleWedge (h : FiniteWedge) (r : TASEP.Positive)
    (y : h.sites) (b : ℝ) :
    mqrCdfOne h r y.val b ≤ mqrCdfOne (singleWedge y.val (h.height y)) r y.val b := by
  classical
  unfold mqrCdfOne
  apply mqrCdf_le_of_wedgeValue_le
  intro x
  by_cases hx : x = y.val
  · subst x
    simp [wedgeValue, singleWedge, y.property]
  · have hnot : x ∉ (singleWedge y.val (h.height y)).sites :=
      fun hm => hx (Finset.mem_singleton.mp hm)
    rw [wedgeValue, dite_eq_right hnot]
    exact bot_le

theorem inversion_tendsto_singleWedge_below {x a b : ℝ} (hb : b < a) :
    Tendsto (fun r : TASEP.Positive => mqrCdfOne (singleWedge x a) r x b)
      positiveAtZero (𝓝 0) := by
  have harg : Tendsto (fun r : TASEP.Positive => r.val ^ (-(1 / 3) : ℝ) * (b - a))
      positiveAtZero atBot :=
    inversion_inverseCubeRoot_tendsto_atTop.atTop_mul_neg (sub_neg.mpr hb) tendsto_const_nhds
  have heq (r : TASEP.Positive) :
      mqrCdfOne (singleWedge x a) r x b =
        mqrCdfOne (singleWedge 0 0) ⟨1, zero_lt_one⟩ 0 (r.val ^ (-(1 / 3) : ℝ) * (b - a)) := by
    rw [mqrCdfOne_singleWedge]
    simp
  simpa only [Function.comp_def, ← heq] using mqrCdfOne_zeroWedge_tendsto_atBot.comp harg

end KPZDirectedLandscape.KPZFixedPoint
