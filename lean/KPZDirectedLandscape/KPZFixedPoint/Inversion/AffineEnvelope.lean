module

public import KPZDirectedLandscape.KPZFixedPoint.Order.GlobalRounding
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

/-! Affine upper envelopes with a strict height slack at one observation. -/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace KPZDirectedLandscape.KPZFixedPoint

private theorem inversion_finiteSlope (h : FiniteWedge) (x a : ℝ)
    (ha : ∀ y : h.sites, y.val = x → h.height y ≤ a) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ y : h.sites, h.height y ≤ a + L * |y.val - x| := by
  classical
  let slope (y : h.sites) := max 0 ((h.height y - a) / |y.val - x|)
  have hs (y : h.sites) : 0 ≤ slope y := le_max_left _ _
  refine ⟨∑ y, slope y, Finset.sum_nonneg (fun y _ => hs y), ?_⟩
  intro y
  by_cases hy : y.val = x
  · simpa only [hy, sub_self, abs_zero, mul_zero, add_zero] using ha y hy
  · have hd : 0 < |y.val - x| := abs_pos.mpr (sub_ne_zero.mpr hy)
    have hsum : (h.height y - a) / |y.val - x| ≤ ∑ z, slope z :=
      (le_max_right _ _).trans (Finset.single_le_sum (fun z _ => hs z) (Finset.mem_univ y))
    linarith [(div_le_iff₀ hd).mp hsum]

/-- At a site below the threshold, or off the finite support, there is an affine upper envelope. -/
theorem inversion_finiteEnvelope (h : FiniteWedge) (x b : ℝ)
    (hb : wedgeValue h x < (b : EReal)) :
    ∃ a L : ℝ, a < b ∧ 0 ≤ L ∧ ∀ y : h.sites, h.height y ≤ a + L * |y.val - x| := by
  classical
  have hex : ∃ a < b, ∀ y : h.sites, y.val = x → h.height y ≤ a := by
    by_cases hx : x ∈ h.sites
    · have hlt : h.height ⟨x, hx⟩ < b := by
        simpa only [wedgeValue, dite_eq_left hx, EReal.coe_lt_coe_iff] using hb
      obtain ⟨a, ha, hab⟩ := exists_between hlt
      refine ⟨a, hab, fun y hy => ?_⟩
      have hy' : y = ⟨x, hx⟩ := Subtype.ext hy
      exact hy' ▸ ha.le
    · refine ⟨b - 1, sub_one_lt b, fun y hy => ?_⟩
      exact (hx (hy ▸ y.property)).elim
  obtain ⟨a, hab, ha⟩ := hex
  obtain ⟨L, hL, hbound⟩ := inversion_finiteSlope h x a ha
  exact ⟨a, L, hab, hL, hbound⟩

/-- Continuity at the observation and a global upper bound give one slope for every restriction. -/
theorem inversion_continuousEnvelope {f : ℝ → ℝ} {x a M : ℝ}
    (hf : ContinuousAt f x) (ha : f x < a) (hM : ∀ y, f y ≤ M) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ y, f y ≤ a + L * |y - x| := by
  obtain ⟨δ, hδ, hnear⟩ := Metric.eventually_nhds_iff_ball.mp
    (hf.eventually_lt_const ha)
  let L := max 0 ((M - a) / δ)
  have hL : 0 ≤ L := le_max_left _ _
  refine ⟨L, hL, fun y => ?_⟩
  by_cases hy : |y - x| < δ
  · have hh := hnear y (by simpa only [Metric.mem_ball, Real.dist_eq] using hy)
    linarith [mul_nonneg hL (abs_nonneg (y - x))]
  · have hfar : M - a ≤ L * |y - x| :=
      ((div_le_iff₀ hδ).mp (le_max_right 0 ((M - a) / δ))).trans
        (mul_le_mul_of_nonneg_left (le_of_not_gt hy) hL)
    linarith [hM y]

end KPZDirectedLandscape.KPZFixedPoint
