module

public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Finset.Max

/-! Finite ordered site sets can be approximated inside a dense increasing union. -/

public section

open Filter Set
open scoped Topology

namespace KPZDirectedLandscape.KPZFixedPoint

/-- A radius small enough that the neighborhoods of ordered sites are ordered. -/
private theorem exists_graph_site_radius {k : ℕ} {x : Fin k → ℝ} (hx : StrictMono x) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ i j, i < j → δ ≤ x j - x i := by
  classical
  let pairs := (Finset.univ : Finset (Fin k × Fin k)).filter (fun ij => ij.1 < ij.2)
  let gaps := insert (1 : ℝ) (pairs.image fun ij => x ij.2 - x ij.1)
  have hg : gaps.Nonempty := ⟨1, Finset.mem_insert_self _ _⟩
  refine ⟨gaps.min' hg, ?_, ?_⟩
  · apply (Finset.lt_min'_iff _ _).mpr
    intro g hg'
    rcases Finset.mem_insert.mp hg' with rfl | hg'
    · exact zero_lt_one
    · obtain ⟨ij, hij, rfl⟩ := Finset.mem_image.mp hg'
      exact sub_pos.mpr (hx (Finset.mem_filter.mp hij).2)
  · intro i j hij
    apply Finset.min'_le
    have hpair : (i, j) ∈ pairs := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩
    exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hpair)

theorem exists_graph_ordered_sites_tendsto {k : ℕ} (x : Fin k → ℝ) (hx : StrictMono x)
    {D : Set ℝ} (hD : Dense D) :
    ∃ y : ℕ → Fin k → ℝ, (∀ n, StrictMono (y n)) ∧ (∀ n i, y n i ∈ D) ∧
      Tendsto y atTop (𝓝 x) := by
  obtain ⟨δ, hδ, hgap⟩ := exists_graph_site_radius hx
  let radius (n : ℕ) := min (δ / 3) (1 / ((n : ℝ) + 1))
  have hr (n : ℕ) : 0 < radius n := lt_min (by positivity) (by positivity)
  choose y hy hd using fun (n : ℕ) (i : Fin k) => hD.exists_dist_lt (x i) (hr n)
  refine ⟨y, ?_, hy, ?_⟩
  · intro n i j hij
    have hi := abs_lt.mp (by simpa only [Real.dist_eq] using hd n i)
    have hj := abs_lt.mp (by simpa only [Real.dist_eq] using hd n j)
    have hr' : radius n ≤ δ / 3 := min_le_left _ _
    linarith only [hi.1, hj.2, hr', hgap i j hij, hδ]
  · apply tendsto_pi_nhds.mpr
    intro i
    refine Metric.tendsto_atTop.mpr fun ε hε => ?_
    have hε' := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually_lt_const hε
    obtain ⟨N, hN⟩ := eventually_atTop.mp hε'
    refine ⟨N, fun n hn => ?_⟩
    rw [dist_comm]
    exact (hd n i).trans_le ((min_le_right _ _).trans (hN n hn).le)

theorem exists_graph_sites_subset_level {k : ℕ} (s : ℕ → Finset ℝ) (hm : Monotone s)
    (y : Fin k → ℝ) (hy : ∀ i, y i ∈ ⋃ n, (s n : Set ℝ)) :
    ∃ N, ∀ i, y i ∈ s N := by
  choose level hlevel using fun i => Set.mem_iUnion.mp (hy i)
  refine ⟨Finset.univ.sup level, fun i => ?_⟩
  exact hm (Finset.le_sup (f := level) (Finset.mem_univ i)) (hlevel i)

end KPZDirectedLandscape.KPZFixedPoint
