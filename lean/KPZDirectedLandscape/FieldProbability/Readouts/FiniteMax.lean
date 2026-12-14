module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Topology.ContinuousMap.Ordered

import Mathlib.Topology.UniformSpace.CompactConvergence

/-!
# Weak convergence under finite maxima of translated slices

Uniform control on the finite union of the images of a compact target set
controls the maximum of the translated slices on that target set.
-/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace KPZDirectedLandscape.FieldProbability

/-- Pointwise maximum of translated slices over a finite nonempty family. -/
@[expose] noncomputable def finiteMaxSlice {X Y ι : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [Fintype ι] [Nonempty ι]
    (a : ι → C(Y, X)) (c : ι → ℝ) (f : C(X, ℝ)) : C(Y, ℝ) :=
  Finset.univ.sup' Finset.univ_nonempty (fun i => ContinuousMap.const Y (c i) + f.comp (a i))

private theorem finiteMaxSlice_apply {X Y ι : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [Fintype ι] [Nonempty ι]
    (a : ι → C(Y, X)) (c : ι → ℝ) (f : C(X, ℝ)) (y : Y) :
    finiteMaxSlice a c f y =
      Finset.univ.sup' Finset.univ_nonempty (fun i => c i + f (a i y)) := by
  simp only [finiteMaxSlice, ContinuousMap.sup'_apply, ContinuousMap.add_apply,
    ContinuousMap.const_apply, ContinuousMap.comp_apply]

private theorem finiteMaxSlice_sup'_le_add {ι : Type*} [Fintype ι] [Nonempty ι]
    {u v : ι → ℝ} {r : ℝ} (h : ∀ i, u i ≤ v i + r) :
    Finset.univ.sup' Finset.univ_nonempty u ≤ Finset.univ.sup' Finset.univ_nonempty v + r := by
  refine Finset.sup'_le _ _ fun i hi => (h i).trans ?_
  exact add_le_add_left (Finset.le_sup' v hi) r

/-- The pointwise finite maximum acts continuously on compact-open field spaces. -/
theorem continuous_finiteMaxSlice {X Y ι : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [Fintype ι] [Nonempty ι]
    (a : ι → C(Y, X)) (c : ι → ℝ) : Continuous (finiteMaxSlice a c) := by
  rw [continuous_iff_continuousAt]
  intro f
  apply ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mpr
  intro K hK
  let L : Set X := ⋃ i, (a i) '' K
  have hL : IsCompact L := isCompact_iUnion fun i => hK.image (a i).continuous
  have hId : Tendsto (fun g : C(X, ℝ) => g) (𝓝 f) (𝓝 f) := tendsto_id
  have hUniform := ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mp hId L hL
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
  refine (Metric.tendstoUniformlyOn_iff.mp hUniform (ε / 2) (half_pos hε)).mono ?_
  intro g hg y hy
  let u : ι → ℝ := fun i => c i + f (a i y)
  let v : ι → ℝ := fun i => c i + g (a i y)
  have hdist (i : ι) : |u i - v i| < ε / 2 := by
    have hmem : a i y ∈ L := mem_iUnion.mpr ⟨i, mem_image_of_mem (a i) hy⟩
    simpa only [u, v, add_sub_add_left_eq_sub, Real.dist_eq] using hg (a i y) hmem
  have huv := finiteMaxSlice_sup'_le_add (u := u) (v := v) (r := ε / 2) fun i =>
    sub_le_iff_le_add'.mp ((le_abs_self (u i - v i)).trans (hdist i).le)
  have hvu := finiteMaxSlice_sup'_le_add (u := v) (v := u) (r := ε / 2) fun i =>
    sub_le_iff_le_add'.mp ((le_abs_self (v i - u i)).trans
      ((abs_sub_comm (u i) (v i)) ▸ (hdist i).le))
  rw [Real.dist_eq, finiteMaxSlice_apply, finiteMaxSlice_apply]
  change |Finset.univ.sup' Finset.univ_nonempty u -
    Finset.univ.sup' Finset.univ_nonempty v| < ε
  rw [abs_sub_lt_iff]
  exact ⟨sub_lt_iff_lt_add'.mpr (huv.trans_lt (add_lt_add_right (half_lt_self hε) _)),
    sub_lt_iff_lt_add'.mpr (hvu.trans_lt (add_lt_add_right (half_lt_self hε) _))⟩

/-- Push-forward by a finite-wedge readout preserves weak convergence. -/
theorem tendsto_map_finiteMaxSlice {X Y ι : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [Fintype ι] [Nonempty ι]
    {μ : ℕ → ProbabilityMeasure C(X, ℝ)} {ν : ProbabilityMeasure C(X, ℝ)}
    (hμ : Tendsto μ atTop (𝓝 ν)) (a : ι → C(Y, X)) (c : ι → ℝ) :
    Tendsto (fun n => (μ n).map (finiteMaxSlice a c)) atTop
      (𝓝 (ν.map (finiteMaxSlice a c))) :=
  ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous μ ν hμ
    (continuous_finiteMaxSlice a c)

end KPZDirectedLandscape.FieldProbability
