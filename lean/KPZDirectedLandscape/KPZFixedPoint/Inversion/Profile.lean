module

public import KPZDirectedLandscape.KPZFixedPoint.Graph.ProfileInfimum
public import KPZDirectedLandscape.KPZFixedPoint.WalkClt.GeometricLaw
import KPZDirectedLandscape.KPZFixedPoint.Inversion.AffineEnvelope
import KPZDirectedLandscape.KPZFixedPoint.Inversion.BelowThreshold
import KPZDirectedLandscape.KPZFixedPoint.Inversion.FiniteWedge
import KPZDirectedLandscape.KPZFixedPoint.Representation.FiniteWedgeCdf
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

/-! Strict small-time inversion for continuous profiles under a parabolic upper bound. -/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace KPZDirectedLandscape.KPZFixedPoint

theorem tendsto_profileCdf_atZero {m : ℕ} (h : ParabolicProfile) (ξ : Fin m → ℝ)
    (hξ : StrictMono ξ) (b : Fin m → ℝ) (hb : ∀ i, h.val (ξ i) ≠ b i) :
    Tendsto (fun r : TASEP.Positive => profileCdf h r ξ hξ b) positiveAtZero
      (𝓝 (if ∀ i, h.val (ξ i) < b i then 1 else 0)) := by
  classical
  by_cases habove : ∀ i, h.val (ξ i) < b i
  · rw [ite_eq_left habove]
    obtain ⟨M, c, hc, hM⟩ := h.property
    have hupper (y : ℝ) : h.val y ≤ M :=
      (hM y).trans (sub_le_self _ (mul_nonneg hc.le (sq_nonneg y)))
    choose a hha hab using fun i => exists_between (habove i)
    choose L hL henv using fun i =>
      inversion_continuousEnvelope h.val.continuous.continuousAt (hha i) hupper
    obtain ⟨G, hG, hbound⟩ := inversion_one_sub_mqrCdf_uniform ξ hξ a b L hab hL
    have hzero : Tendsto (fun r : TASEP.Positive => 1 - profileCdf h r ξ hξ b)
        positiveAtZero (𝓝 0) := by
      refine squeeze_zero'
        (Eventually.of_forall fun r => sub_nonneg.mpr (profileCdf_mem_Icc h r ξ hξ b).2) ?_ hG
      filter_upwards [hbound] with r hr
      have hlower : 1 - G r ≤ profileCdf h r ξ hξ b := by
        apply le_profileCdf h r ξ hξ b
        intro s hs
        have hgraph := hr (graphWedge h.val s hs) fun i y => henv i y.val
        linarith
      linarith
    simpa only [sub_sub_cancel, sub_zero] using
      (tendsto_const_nhds (x := (1 : ℝ))).sub hzero
  · rw [ite_eq_right habove]
    obtain ⟨i, hi⟩ := not_forall.mp habove
    have hsmall : b i < h.val (ξ i) :=
      lt_of_le_of_ne (le_of_not_gt hi) (hb i).symm
    let s : Finset ℝ := {ξ i}
    have hs : s.Nonempty := Finset.singleton_nonempty _
    let w := graphWedge h.val s hs
    let y : w.sites := ⟨ξ i, Finset.mem_singleton_self _⟩
    refine squeeze_zero (fun r => (profileCdf_mem_Icc h r ξ hξ b).1) (fun r => ?_)
      (inversion_tendsto_singleWedge_below (x := ξ i) hsmall)
    exact (profileCdf_le_graphWedge h r ξ hξ b s hs).trans
      ((mqrCdf_le_onePoint w r ξ hξ b i).trans (inversion_mqrCdfOne_le_singleWedge w r y (b i)))

end KPZDirectedLandscape.KPZFixedPoint
