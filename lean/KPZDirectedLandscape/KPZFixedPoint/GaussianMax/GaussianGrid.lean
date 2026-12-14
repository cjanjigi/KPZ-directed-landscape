module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Topology.Order.Lattice

/-! Independent diffusion-two Gaussian increments on a finite grid with a zero initial sum. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace KPZDirectedLandscape.KPZFixedPoint

def gridPartialSum {n : ℕ} (w : Fin n → ℝ) (j : Fin (n + 1)) : ℝ :=
  ∑ i : Fin n, if i.val < j.val then w i else 0

noncomputable def gaussianIncrementMeasure {n : ℕ} (t : Fin (n + 1) → ℝ) :
    Measure (Fin n → ℝ) :=
  Measure.pi fun i => gaussianReal 0 (Real.toNNReal (2 * (t i.succ - t i.castSucc)))

noncomputable def gridAbsMaximum {n : ℕ} (w : Fin n → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun j => |gridPartialSum w j|)

instance gaussianIncrementMeasure_probability {n : ℕ} (t : Fin (n + 1) → ℝ) :
    IsProbabilityMeasure (gaussianIncrementMeasure t) := by
  unfold gaussianIncrementMeasure
  infer_instance

@[simp] theorem gridPartialSum_zero {n : ℕ} (w : Fin n → ℝ) :
    gridPartialSum w 0 = 0 := by
  simp [gridPartialSum]

theorem gridAbsMaximum_nonneg {n : ℕ} (w : Fin n → ℝ) : 0 ≤ gridAbsMaximum w := by
  refine (abs_nonneg (gridPartialSum w 0)).trans ?_
  exact Finset.le_sup' (fun j => |gridPartialSum w j|) (Finset.mem_univ 0)

theorem le_gridAbsMaximum_iff {n : ℕ} {w : Fin n → ℝ} {u : ℝ} :
    u ≤ gridAbsMaximum w ↔ ∃ j : Fin (n + 1), u ≤ |gridPartialSum w j| := by
  simp only [gridAbsMaximum, Finset.le_sup'_iff, Finset.mem_univ, true_and]

theorem continuous_gridAbsMaximum {n : ℕ} : Continuous (gridAbsMaximum (n := n)) := by
  apply Continuous.finset_sup'_apply
  intro j _
  apply Continuous.abs
  apply continuous_finsetSum
  intro i _
  split_ifs
  · exact continuous_apply _
  · exact continuous_const

theorem gaussianGrid_time_sum {n : ℕ} (t : Fin (n + 1) → ℝ) :
    ∑ i : Fin n, (t i.succ - t i.castSucc) = t (Fin.last n) - t 0 := by
  have h := (Fin.sum_univ_succ t).symm.trans (Fin.sum_univ_castSucc t)
  rw [Finset.sum_sub_distrib]
  linarith

end KPZDirectedLandscape.KPZFixedPoint
