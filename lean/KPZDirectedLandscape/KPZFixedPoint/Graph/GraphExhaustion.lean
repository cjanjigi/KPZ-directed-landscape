module

public import KPZDirectedLandscape.KPZFixedPoint.Graph.ProfileInfimum
public import KPZDirectedLandscape.KPZFixedPoint.Order.GlobalRounding
import KPZDirectedLandscape.KPZFixedPoint.Graph.DenseSites
import KPZDirectedLandscape.KPZFixedPoint.SiteContinuity.CdfLimit
import Mathlib.Data.Finset.Sort
import Mathlib.Topology.Order.MonotoneConvergence

/-!
The infimum reached along an increasing dense exhaustion equals the infimum over
all finite graph restrictions. Approximation of each ordered support supplies
the inequality from the exhaustion limit to the unrestricted infimum.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace KPZDirectedLandscape.KPZFixedPoint

private theorem graphWedge_value_mono (h : C(ℝ, ℝ)) {s t : Finset ℝ}
    (hs : s.Nonempty) (ht : t.Nonempty) (hst : s ⊆ t) (x : ℝ) :
    wedgeValue (graphWedge h s hs) x ≤ wedgeValue (graphWedge h t ht) x := by
  classical
  by_cases hx : x ∈ s
  · have hxt := hst hx
    simp [wedgeValue, graphWedge, hx, hxt]
  · simp [wedgeValue, graphWedge, hx]

private theorem indexedGraphWedge_eq {k : ℕ} (h : C(ℝ, ℝ))
    (x : Fin (k + 1) → ℝ) (hx : Function.Injective x) (t : Finset ℝ) (ht : t.Nonempty)
    (himage : Finset.univ.image x = t) :
    indexedWedge x (fun i => h (x i)) = graphWedge h t ht := by
  classical
  subst t
  unfold indexedWedge graphWedge
  congr 1
  funext z
  obtain ⟨i, _, hi⟩ := Finset.mem_image.mp z.property
  change (∑ j, if x j = z.val then h (x j) else 0) = h z.val
  rw [← hi]
  simp only [hx.eq_iff, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

theorem tendsto_graphWedge_profileCdf_of_inputs
    (h_mqrCdf_le_of_wedgeValue_le :
      ∀ {m : ℕ} (f g : FiniteWedge) (r : TASEP.Positive)
        (ξ : Fin m → ℝ) (hξ : StrictMono ξ) (b : Fin m → ℝ),
        (∀ x, wedgeValue f x ≤ wedgeValue g x) →
          mqrCdf g r ξ hξ b ≤ mqrCdf f r ξ hξ b)
    {m : ℕ} (h : ParabolicProfile) (r : TASEP.Positive)
    (ξ : Fin m → ℝ) (hξ : StrictMono ξ) (b : Fin m → ℝ) (s : ℕ → Finset ℝ)
    (hs : ∀ n, (s n).Nonempty) (hm : Monotone s)
    (hd : Dense (⋃ n, (s n : Set ℝ))) :
    Tendsto (fun n => mqrCdf (graphWedge h.val (s n) (hs n)) r ξ hξ b) atTop
      (𝓝 (profileCdf h r ξ hξ b)) := by
  classical
  let cdf (n : ℕ) := mqrCdf (graphWedge h.val (s n) (hs n)) r ξ hξ b
  have hanti : Antitone cdf := fun i j hij =>
    h_mqrCdf_le_of_wedgeValue_le _ _ r ξ hξ b (graphWedge_value_mono h.val _ _ (hm hij))
  have hprofile (n : ℕ) : profileCdf h r ξ hξ b ≤ cdf n :=
    profileCdf_le_graphWedge h r ξ hξ b (s n) (hs n)
  have hbelow : BddBelow (range cdf) := by
    refine ⟨profileCdf h r ξ hξ b, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact hprofile n
  have hle : profileCdf h r ξ hξ b ≤ ⨅ n, cdf n := le_ciInf hprofile
  have hge : (⨅ n, cdf n) ≤ profileCdf h r ξ hξ b := by
    apply le_profileCdf h r ξ hξ b
    intro t ht
    let k := t.card - 1
    have hk : t.card = k + 1 := (Nat.sub_add_cancel (Finset.card_pos.mpr ht)).symm
    let x := t.orderEmbOfFin hk
    have hx : StrictMono x := x.strictMono
    have hximage : Finset.univ.image x = t := by
      apply Finset.coe_injective
      rw [Finset.coe_image, Finset.coe_univ, Set.image_univ, Finset.range_orderEmbOfFin]
    obtain ⟨y, hy, hyD, hty⟩ := exists_graph_ordered_sites_tendsto x hx hd
    have ha : Tendsto (fun n i => h.val (y n i)) atTop (𝓝 fun i => h.val (x i)) := by
      apply tendsto_pi_nhds.mpr
      intro i
      exact (h.val.continuous.tendsto (x i)).comp (tendsto_pi_nhds.mp hty i)
    have hlimit := tendsto_mqrCdf_indexedWedge y (fun n i => h.val (y n i)) x
      (fun i => h.val (x i)) hy hx hty ha r ξ b hξ
    rw [indexedGraphWedge_eq h.val x hx.injective t ht hximage] at hlimit
    apply ge_of_tendsto' hlimit
    intro n
    obtain ⟨N, hN⟩ := exists_graph_sites_subset_level s hm (y n) (hyD n)
    let u := Finset.univ.image (y n)
    have hu : u.Nonempty := Finset.univ_nonempty.image (y n)
    have hus : u ⊆ s N := by
      intro z hz
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hz
      exact hN i
    rw [indexedGraphWedge_eq h.val (y n) (hy n).injective u hu rfl]
    exact (ciInf_le hbelow N).trans
      (h_mqrCdf_le_of_wedgeValue_le _ _ r ξ hξ b (graphWedge_value_mono h.val hu (hs N) hus))
  rw [← le_antisymm hge hle]
  exact tendsto_atTop_ciInf hanti hbelow

end KPZDirectedLandscape.KPZFixedPoint
