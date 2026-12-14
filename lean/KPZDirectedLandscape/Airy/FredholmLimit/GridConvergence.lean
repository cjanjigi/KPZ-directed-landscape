module

public import KPZDirectedLandscape.Airy.FredholmLimit.RefiningGrids
public import KPZDirectedLandscape.Airy.Admissible.AiryFredholm
public import KPZDirectedLandscape.Airy.CellCompression.CellKernel
public import KPZDirectedLandscape.Airy.Trace.Diagonal
import KPZDirectedLandscape.Airy.CellCompression.Determinant
import KPZDirectedLandscape.Fredholm.Limit.Dominated
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
Cell averages converge on each half-line, including on the diagonal. A common
exponential envelope gives convergence of both the Fredholm series and the trace.
The series is the one in MQR, Appendix A, (A.1).
-/

public section

open Filter MeasureTheory Set
open scoped BigOperators ENNReal Topology

namespace KPZDirectedLandscape.Airy

private abbrev cell {s : ℝ} {n : ℕ} (P : AiryCellPartition s n) (i : Fin n) : Set ℝ :=
  Ioc (P.left i) (P.right i)

private abbrev cellWidth {s : ℝ} {n : ℕ} (P : AiryCellPartition s n) (i : Fin n) : ℝ :=
  P.right i - P.left i

private noncomputable abbrev cellRectangleMeasure {s : ℝ} {n : ℕ}
    (P : AiryCellPartition s n) (i j : Fin n) : Measure (ℝ × ℝ) :=
  (volume.restrict (cell P i)).prod (volume.restrict (cell P j))

private theorem cellRectangleMeasure_mass {s : ℝ} {n : ℕ}
    (P : AiryCellPartition s n) (i j : Fin n) :
    (cellRectangleMeasure P i j).real univ = cellWidth P i * cellWidth P j := by
  rw [← univ_prod_univ, measureReal_prod_prod]
  simp only [measureReal_def, Measure.restrict_apply_univ, Real.volume_Ioc,
    ENNReal.toReal_ofReal (sub_nonneg.mpr (P.left_lt_right _).le)]

private theorem norm_cellRectangle_integral_div_le {s C : ℝ} {n : ℕ}
    (P : AiryCellPartition s n) (i j : Fin n) (f : ℝ × ℝ → ℝ)
    (h : ∀ u ∈ cell P i, ∀ v ∈ cell P j, ‖f (u, v)‖ ≤ C) :
    ‖(∫ p, f p ∂(cellRectangleMeasure P i j)) / (cellWidth P i * cellWidth P j)‖ ≤ C := by
  have (l : Fin n) : IsFiniteMeasure (volume.restrict (cell P l)) :=
    isFiniteMeasure_restrict.mpr (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
  have hpos : 0 < cellWidth P i * cellWidth P j :=
    mul_pos (sub_pos.mpr (P.left_lt_right i)) (sub_pos.mpr (P.left_lt_right j))
  rw [norm_div, Real.norm_of_nonneg hpos.le, div_le_iff₀ hpos, ← cellRectangleMeasure_mass]
  apply norm_integral_le_of_norm_le_const
  rw [cellRectangleMeasure, Measure.prod_restrict]
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ).prod volume)
    (measurableSet_Ioc.prod measurableSet_Ioc : MeasurableSet (cell P i ×ˢ cell P j))] with p hp
  exact h p.1 hp.1 p.2 hp.2

private theorem dist_le_cellWidth {s u x : ℝ} {n : ℕ} {P : AiryCellPartition s n} {i : Fin n}
    (hu : u ∈ cell P i) (hx : x ∈ cell P i) : dist u x ≤ cellWidth P i := by
  rw [Real.dist_eq, abs_le]
  exact ⟨by linarith [hu.1, hx.2], by linarith [hu.2, hx.1]⟩

private theorem norm_airyCellKernel_sub_le {s x y ε : ℝ} {n : ℕ}
    (P : AiryCellPartition s n) {i j : Fin n} (hx : x ∈ cell P i) (hy : y ∈ cell P j)
    (h : ∀ u ∈ cell P i, ∀ v ∈ cell P j, ‖airyGramKernel u v - airyGramKernel x y‖ ≤ ε) :
    ‖airyCellKernel P x y - airyGramKernel x y‖ ≤ ε := by
  have (l : Fin n) : IsFiniteMeasure (volume.restrict (cell P l)) :=
    isFiniteMeasure_restrict.mpr (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
  have hpos : 0 < cellWidth P i * cellWidth P j :=
    mul_pos (sub_pos.mpr (P.left_lt_right i)) (sub_pos.mpr (P.left_lt_right j))
  have havg : (∫ _ : ℝ × ℝ, airyGramKernel x y ∂(cellRectangleMeasure P i j)) /
      (cellWidth P i * cellWidth P j) = airyGramKernel x y := by
    rw [integral_const, smul_eq_mul, cellRectangleMeasure_mass, mul_div_cancel_left₀ _ hpos.ne']
  have hb := norm_cellRectangle_integral_div_le P i j
    (fun p => airyGramKernel p.1 p.2 - airyGramKernel x y) h
  rw [integral_sub (integrable_airyGramKernel_cellAverage P i j) (integrable_const _),
    sub_div, havg] at hb
  rwa [airyCellKernel_eq_average P hx hy]

private theorem eventually_mem_airyRefiningGrid {s t x : ℝ} (hst : s ≤ t) (hx : s < x) :
    ∀ᶠ k in atTop, ∃ i, x ∈ cell (airyRefiningGrid hst k) i := by
  obtain ⟨N, hN⟩ := exists_nat_ge (x - t)
  filter_upwards [eventually_ge_atTop N] with k hk
  have hk' : (N : ℝ) ≤ k := by exact_mod_cast hk
  exact airyRefiningGrid_covers hst k ⟨hx, by linarith⟩

private theorem tendsto_airyRefiningGrid_kernel {s t x y : ℝ} (hst : s ≤ t)
    (hx : s < x) (hy : s < y) :
    Tendsto (fun k => airyCellKernel (airyRefiningGrid hst k) x y) atTop
      (𝓝 (airyGramKernel x y)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ, hδ, hcont⟩ := Metric.continuousAt_iff.mp
    (continuous_airyGramKernel.continuousAt (x := (x, y))) (ε / 2) (by positivity)
  have hmesh : ∀ᶠ k : ℕ in atTop, 1 / ((k : ℝ) + 1) < δ :=
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually (gt_mem_nhds hδ)
  have hevent : ∀ᶠ k in atTop,
      dist (airyCellKernel (airyRefiningGrid hst k) x y) (airyGramKernel x y) < ε := by
    filter_upwards [hmesh, eventually_mem_airyRefiningGrid hst hx,
      eventually_mem_airyRefiningGrid hst hy] with k hk hxc hyc
    obtain ⟨i, hi⟩ := hxc
    obtain ⟨j, hj⟩ := hyc
    have hosc : ‖airyCellKernel (airyRefiningGrid hst k) x y - airyGramKernel x y‖ ≤ ε / 2 := by
      apply norm_airyCellKernel_sub_le _ hi hj
      intro u hu v hv
      have hd : dist (u, v) (x, y) < δ := by
        rw [Prod.dist_eq, max_lt_iff]
        exact ⟨((dist_le_cellWidth hu hi).trans (airyRefiningGrid_mesh hst k i)).trans_lt hk,
          ((dist_le_cellWidth hv hj).trans (airyRefiningGrid_mesh hst k j)).trans_lt hk⟩
      exact (by simpa only [Real.dist_eq, Real.norm_eq_abs, Function.uncurry] using (hcont hd).le)
    rw [dist_eq_norm]
    exact hosc.trans_lt (half_lt_self hε)
  exact eventually_atTop.mp hevent

private theorem norm_airyRefiningGrid_kernel_le {s t C : ℝ} (hst : s ≤ t) (hC : 0 ≤ C)
    (hbound : ∀ x y, ‖airyGramKernel x y‖ ≤ C * Real.exp (-x) * Real.exp (-y))
    (k : ℕ) (x y : ℝ) :
    ‖airyCellKernel (airyRefiningGrid hst k) x y‖ ≤
      C * Real.exp 2 * Real.exp (-x) * Real.exp (-y) := by
  let P := airyRefiningGrid hst k
  by_cases hx : ∃ i, x ∈ cell P i
  · by_cases hy : ∃ j, y ∈ cell P j
    · obtain ⟨i, hi⟩ := hx
      obtain ⟨j, hj⟩ := hy
      rw [airyCellKernel_eq_average P hi hj]
      apply norm_cellRectangle_integral_div_le
      intro u hu v hv
      have hw : 1 / ((k : ℝ) + 1) ≤ 1 :=
        (div_le_iff₀ (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) k])
      have hu' := ((dist_le_cellWidth hu hi).trans (airyRefiningGrid_mesh hst k i)).trans hw
      have hv' := ((dist_le_cellWidth hv hj).trans (airyRefiningGrid_mesh hst k j)).trans hw
      rw [Real.dist_eq, abs_le] at hu' hv'
      calc
        ‖airyGramKernel u v‖ ≤ C * Real.exp (-u) * Real.exp (-v) := hbound u v
        _ ≤ C * Real.exp (1 - x) * Real.exp (1 - y) := by
          gcongr <;> linarith [hu'.1, hv'.1]
        _ = _ := by
          rw [Real.exp_sub, Real.exp_sub, Real.exp_neg, Real.exp_neg, show (2 : ℝ) = 1 + 1 by norm_num,
            Real.exp_add]
          simp only [div_eq_mul_inv]
          ring
    · rw [airyCellKernel_eq_zero_of_not_mem P (Or.inr (not_exists.mp hy)), norm_zero]
      positivity
  · rw [airyCellKernel_eq_zero_of_not_mem P (Or.inl (not_exists.mp hx)), norm_zero]
    positivity

private theorem integrable_airyGrid_envelope (r D : ℝ) :
    Integrable (fun x : ℝ => D * Real.exp (-x) * Real.exp (-x)) (volume.restrict (Ioi r)) := by
  have h : IntegrableOn (fun x : ℝ => D * Real.exp (-2 * x)) (Ioi r) :=
    (integrableOn_exp_mul_Ioi (a := -2) (by norm_num) r).const_mul D
  simpa only [IntegrableOn, mul_assoc, ← Real.exp_add,
    show ∀ x : ℝ, -x + -x = -2 * x by intro x; ring] using h

/-- The same sequence of cell kernels works at any half-line threshold above the lower endpoint. -/
theorem tendsto_airyRefiningGrid_det {s t r : ℝ} (hst : s ≤ t) (hsr : s ≤ r) :
    Tendsto (fun k => Fredholm.detOneSub (airyCellFredholmKernel (airyRefiningGrid hst k) r))
      atTop (𝓝 (tracyWidomGUE r)) := by
  obtain ⟨C, hC, hbound⟩ := norm_airyGramKernel_le_exp
  exact Fredholm.tendsto_detOneSub_of_bound
    (a := fun x => C * Real.exp 2 * Real.exp (-x)) (b := fun y => Real.exp (-y)) (s := Ioi r)
    (fun _ => by positivity) (fun _ => by positivity)
    (integrable_airyGrid_envelope r (C * Real.exp 2))
    (Eventually.of_forall (norm_airyRefiningGrid_kernel_le hst hC.le hbound))
    (ae_restrict_mem measurableSet_Ioi)
    (fun x hx y hy => tendsto_airyRefiningGrid_kernel hst (hsr.trans_lt hx) (hsr.trans_lt hy))

/-- The diagonal integrals of the cell kernels converge to the Airy trace. -/
theorem tendsto_airyRefiningGrid_trace {s t : ℝ} (hst : s ≤ t) :
    Tendsto (fun k => ∫ x in Ioi s, airyCellKernel (airyRefiningGrid hst k) x x)
      atTop (𝓝 (airyTrace s)) := by
  obtain ⟨C, hC, hbound⟩ := norm_airyGramKernel_le_exp
  refine tendsto_integral_filter_of_dominated_convergence
    (fun x => C * Real.exp 2 * Real.exp (-x) * Real.exp (-x))
    (Eventually.of_forall fun k =>
      (integral_airyCellKernel_diag (airyRefiningGrid hst k)).1.aestronglyMeasurable)
    (Eventually.of_forall fun k =>
      Eventually.of_forall fun x => norm_airyRefiningGrid_kernel_le hst hC.le hbound k x x)
    (integrable_airyGrid_envelope s (C * Real.exp 2)) ?_
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with x hx
  exact tendsto_airyRefiningGrid_kernel hst hx hx

end KPZDirectedLandscape.Airy
