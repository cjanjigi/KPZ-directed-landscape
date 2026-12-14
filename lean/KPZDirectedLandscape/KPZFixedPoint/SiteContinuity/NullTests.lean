module

public import KPZDirectedLandscape.KPZFixedPoint.SiteContinuity.CoupledGrid
public import KPZDirectedLandscape.Frozen.Defs.HittingAiryIntegrand
public import KPZDirectedLandscape.TASEP.Pack.Wedge
import Mathlib.MeasureTheory.Measure.Prod

/-! First-hit tests in the common coordinates and their stability off a null set. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace KPZDirectedLandscape.KPZFixedPoint

def siteGridFirstHit {n : ℕ} (x a : Fin (n + 1) → ℝ) (z : ℝ)
    (w : Fin (n + 1) → ℝ) (i : Fin (n + 1)) : Prop :=
  z + siteGridDisplacement x w i ≤ a i ∧
    ∀ j, i < j → a j < z + siteGridDisplacement x w j

open Classical in
theorem siteGrid_hittingAiryIntegrand_eq {n : ℕ} {x a : Fin (n + 1) → ℝ}
    (hx : StrictMono x) (hneg : ∀ i, x i < 0) (r : TASEP.Positive) (q z v : ℝ)
    (i : Fin (n + 1)) (w : Fin (n + 1) → ℝ) :
    hittingAiryIntegrand (indexedWedge x a) true r q z v
      (indexedWedgeEquiv hx.injective i) (siteGridSample hx.injective w) =
      if siteGridFirstHit x a z w i then
        airyKernel r (q + x i) (z + siteGridDisplacement x w i) v else 0 := by
  classical
  unfold hittingAiryIntegrand
  simp only [sideDistance, ite_true, indexedWedgeEquiv_val,
    siteGridDisplacement_eq hx hneg, indexedWedge_height_equiv, sub_neg_eq_add]
  have htest :
      (0 ≤ -x i ∧ z + siteGridDisplacement x w i ≤ a i ∧
        ∀ j : (indexedWedge x a).sites, 0 ≤ -j.val → -j.val < -x i →
          (indexedWedge x a).height j <
            z + gridBrownian (indexedWedge x a).sites (siteGridSample hx.injective w) j) ↔
      siteGridFirstHit x a z w i := by
    unfold siteGridFirstHit
    constructor
    · rintro ⟨_, hi, hprev⟩
      refine ⟨hi, fun j hj => ?_⟩
      have hh := hprev (indexedWedgeEquiv hx.injective j)
        (neg_nonneg.mpr (hneg j).le) (neg_lt_neg (hx hj))
      simpa only [indexedWedge_height_equiv, siteGridDisplacement_eq hx hneg] using hh
    · rintro ⟨hi, hprev⟩
      refine ⟨neg_nonneg.mpr (hneg i).le, hi, ?_⟩
      intro j
      obtain ⟨k, rfl⟩ := (indexedWedgeEquiv (a := a) hx.injective).surjective j
      intro _ hj
      have h := hprev k (hx.lt_iff_lt.mp (neg_lt_neg_iff.mp hj))
      simpa only [indexedWedge_height_equiv, siteGridDisplacement_eq hx hneg] using h
  by_cases hh : siteGridFirstHit x a z w i
  · rw [ite_eq_left (htest.mpr hh), ite_eq_left hh]
  · rw [ite_eq_right (htest.not.mpr hh), ite_eq_right hh]

/-- At almost every anchor, the limiting comparisons are strict on a common
conull set of normal samples for all labels. -/
theorem siteGrid_ae_no_ties {n : ℕ} (x a : Fin (n + 1) → ℝ) :
    ∀ᵐ z ∂(volume : Measure ℝ), ∀ᵐ w ∂siteStandardGaussian n,
      ∀ i, z + siteGridDisplacement x w i ≠ a i := by
  have hm : MeasurableSet {p : ℝ × (Fin (n + 1) → ℝ) |
      ∀ i, p.1 + siteGridDisplacement x p.2 i ≠ a i} := by
    have hset (i : Fin (n + 1)) : MeasurableSet
        {p : ℝ × (Fin (n + 1) → ℝ) | p.1 + siteGridDisplacement x p.2 i ≠ a i} :=
      (measurableSet_eq_fun (measurable_fst.add
        ((siteGridDisplacement_measurable x i).comp measurable_snd)) measurable_const).compl
    convert MeasurableSet.iInter hset using 1
    ext p
    simp
  apply (Measure.ae_ae_comm hm).mpr
  filter_upwards with w
  apply Filter.eventually_all.mpr
  intro i
  filter_upwards [(volume : Measure ℝ).ae_ne (a i - siteGridDisplacement x w i)] with z hz
  exact fun h => hz (eq_sub_of_add_eq h)

theorem siteGrid_firstHit_eventually_iff {n : ℕ}
    (x a : ℕ → Fin (n + 1) → ℝ) (x₀ a₀ : Fin (n + 1) → ℝ)
    (hcx : Tendsto x atTop (𝓝 x₀)) (hca : Tendsto a atTop (𝓝 a₀))
    (z : ℝ) (w : Fin (n + 1) → ℝ) (hw : ∀ i, z + siteGridDisplacement x₀ w i ≠ a₀ i) :
    ∀ᶠ k in atTop, ∀ i, siteGridFirstHit (x k) (a k) z w i ↔ siteGridFirstHit x₀ a₀ z w i := by
  have ht (i : Fin (n + 1)) :
      Tendsto (fun k => z + siteGridDisplacement (x k) w i - a k i) atTop
        (𝓝 (z + siteGridDisplacement x₀ w i - a₀ i)) :=
    (tendsto_const_nhds.add ((siteGridDisplacement_continuous w i).continuousAt.tendsto.comp
      hcx)).sub ((continuous_apply i).continuousAt.tendsto.comp hca)
  have he (i : Fin (n + 1)) : ∀ᶠ k in atTop,
      (z + siteGridDisplacement (x k) w i ≤ a k i ↔
        z + siteGridDisplacement x₀ w i ≤ a₀ i) := by
    rcases lt_or_gt_of_ne (hw i) with h | h
    · filter_upwards [(ht i).eventually_lt_const (sub_neg.mpr h)] with k hk
      exact iff_of_true (sub_neg.mp hk).le h.le
    · filter_upwards [(ht i).eventually_const_lt (sub_pos.mpr h)] with k hk
      exact iff_of_false (not_le_of_gt (sub_pos.mp hk)) (not_le_of_gt h)
  filter_upwards [Filter.eventually_all.mpr he] with k hk
  intro i
  unfold siteGridFirstHit
  exact and_congr (hk i) (forall_congr' fun j =>
    imp_congr_right fun _ => not_le.symm.trans ((not_congr (hk j)).trans not_le))

end KPZDirectedLandscape.KPZFixedPoint
