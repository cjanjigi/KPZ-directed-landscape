module

public import KPZDirectedLandscape.Airy.CellCompression.Cells
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Order.Interval.Set.Union

/-!
Explicit half-open grids with a common boundary at the two comparison thresholds.
The lower block has zero cells when the thresholds coincide.
-/

public section

open Filter MeasureTheory Set
open scoped BigOperators ENNReal Topology

namespace KPZDirectedLandscape.Airy

private noncomputable def intervalCellCount (a b : ℝ) (k : ℕ) : ℕ :=
  ⌈(b - a) * ((k : ℝ) + 1)⌉₊

private noncomputable def intervalGridPoint (a b : ℝ) (k i : ℕ) : ℝ :=
  a + (i : ℝ) * ((b - a) / (intervalCellCount a b k : ℝ))

private theorem interval_length_pos_of_cell {a b : ℝ} {k : ℕ}
    (i : Fin (intervalCellCount a b k)) : 0 < b - a := by
  have hn : 0 < intervalCellCount a b k := Nat.zero_lt_of_lt i.isLt
  have hp := Nat.ceil_pos.mp hn
  change 0 < (b - a) * ((k : ℝ) + 1) at hp
  exact pos_of_mul_pos_left hp (by positivity)

private theorem intervalGridPoint_zero (a b : ℝ) (k : ℕ) :
    intervalGridPoint a b k 0 = a := by
  simp [intervalGridPoint]

private theorem intervalGridPoint_last {a b : ℝ} (hab : a ≤ b) (k : ℕ) :
    intervalGridPoint a b k (intervalCellCount a b k) = b := by
  rcases hab.eq_or_lt with rfl | hab
  · simp [intervalGridPoint]
  · have hn : 0 < intervalCellCount a b k :=
      Nat.ceil_pos.mpr (mul_pos (sub_pos.mpr hab) (by positivity))
    have hn' : (intervalCellCount a b k : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    unfold intervalGridPoint
    rw [mul_div_cancel₀ _ hn']
    ring

private theorem intervalGridPoint_mono {a b : ℝ} (hab : a ≤ b) (k : ℕ) :
    Monotone (intervalGridPoint a b k) := by
  intro i j hij
  have hij' : (i : ℝ) ≤ (j : ℝ) := by exact_mod_cast hij
  have hd : 0 ≤ (b - a) / (intervalCellCount a b k : ℝ) :=
    div_nonneg (sub_nonneg.mpr hab) (Nat.cast_nonneg _)
  exact add_le_add_right (mul_le_mul_of_nonneg_right hij' hd) a

private theorem intervalGridPoint_left_le {a b : ℝ} (hab : a ≤ b) {k : ℕ}
    (i : Fin (intervalCellCount a b k)) : a ≤ intervalGridPoint a b k i := by
  conv_lhs => rw [← intervalGridPoint_zero a b k]
  exact intervalGridPoint_mono hab k (Nat.zero_le _)

private theorem intervalGridPoint_right_le {a b : ℝ} (hab : a ≤ b) {k : ℕ}
    (i : Fin (intervalCellCount a b k)) : intervalGridPoint a b k (i.val + 1) ≤ b := by
  conv_rhs => rw [← intervalGridPoint_last hab k]
  exact intervalGridPoint_mono hab k i.isLt

private theorem intervalGridPoint_width (a b : ℝ) (k i : ℕ) :
    intervalGridPoint a b k (i + 1) - intervalGridPoint a b k i =
      (b - a) / (intervalCellCount a b k : ℝ) := by
  simp only [intervalGridPoint, Nat.cast_add, Nat.cast_one]
  ring

private theorem intervalGridPoint_lt {a b : ℝ} {k : ℕ}
    (i : Fin (intervalCellCount a b k)) :
    intervalGridPoint a b k i < intervalGridPoint a b k (i.val + 1) := by
  apply sub_pos.mp
  rw [intervalGridPoint_width]
  exact div_pos (interval_length_pos_of_cell i) (by exact_mod_cast Nat.zero_lt_of_lt i.isLt)

private theorem intervalGridPoint_mesh {a b : ℝ} {k : ℕ}
    (i : Fin (intervalCellCount a b k)) :
    intervalGridPoint a b k (i.val + 1) - intervalGridPoint a b k i ≤ 1 / ((k : ℝ) + 1) := by
  rw [intervalGridPoint_width]
  have hn : 0 < (intervalCellCount a b k : ℝ) := by
    exact_mod_cast Nat.zero_lt_of_lt i.isLt
  rw [div_le_div_iff₀ hn (by positivity), one_mul]
  exact Nat.le_ceil _

private theorem intervalGrid_disjoint {a b : ℝ} (hab : a ≤ b) {k : ℕ}
    {i j : Fin (intervalCellCount a b k)} (hij : i ≠ j) :
    Disjoint (Ioc (intervalGridPoint a b k i) (intervalGridPoint a b k (i.val + 1)))
      (Ioc (intervalGridPoint a b k j) (intervalGridPoint a b k (j.val + 1))) := by
  rw [Set.disjoint_left]
  intro x hi hj
  rcases lt_or_gt_of_ne hij with h | h
  · exact (not_lt_of_ge (hi.2.trans (intervalGridPoint_mono hab k h))) hj.1
  · exact (not_lt_of_ge (hj.2.trans (intervalGridPoint_mono hab k h))) hi.1

private theorem intervalGrid_covers {a b x : ℝ} (hab : a ≤ b) (k : ℕ) (hx : x ∈ Ioc a b) :
    ∃ i : Fin (intervalCellCount a b k),
      x ∈ Ioc (intervalGridPoint a b k i) (intervalGridPoint a b k (i.val + 1)) := by
  have hx' : x ∈ Ioc (intervalGridPoint a b k 0)
      (intervalGridPoint a b k (intervalCellCount a b k)) := by
    simpa only [intervalGridPoint_zero, intervalGridPoint_last hab k] using hx
  have h := Ioc_subset_biUnion_Ioc (intervalCellCount a b k) (intervalGridPoint a b k) hx'
  obtain ⟨i, hi, hxi⟩ := Set.mem_iUnion₂.mp h
  exact ⟨⟨i, Finset.mem_range.mp hi⟩, hxi⟩

/-- Number of cells in the two consecutive blocks of the aligned grid. -/
noncomputable def airyGridSize (s t : ℝ) (k : ℕ) : ℕ :=
  intervalCellCount s t k + intervalCellCount t (t + (k : ℝ) + 1) k

private noncomputable def airyGridPoint (s t : ℝ) (k : ℕ) (i : Fin (airyGridSize s t k))
    (offset : ℕ) : ℝ :=
  Sum.elim (fun j => intervalGridPoint s t k (j.val + offset))
    (fun j => intervalGridPoint t (t + (k : ℝ) + 1) k (j.val + offset))
    (finSumFinEquiv.symm i)

private theorem airyGrid_cutoff_le (t : ℝ) (k : ℕ) : t ≤ t + (k : ℝ) + 1 := by
  linarith [Nat.cast_nonneg (α := ℝ) k]

/-- Divide `(s,t]` and `(t,t+k+1]` into cells of width at most `1/(k+1)`. -/
noncomputable def airyRefiningGrid {s t : ℝ} (hst : s ≤ t) (k : ℕ) :
    AiryCellPartition s (airyGridSize s t k) where
  left i := airyGridPoint s t k i 0
  right i := airyGridPoint s t k i 1
  threshold_le_left i := by
    unfold airyGridPoint
    cases finSumFinEquiv.symm i with
    | inl j => exact intervalGridPoint_left_le hst j
    | inr j => exact hst.trans (intervalGridPoint_left_le (airyGrid_cutoff_le t k) j)
  left_lt_right i := by
    unfold airyGridPoint
    cases finSumFinEquiv.symm i with
    | inl j => exact intervalGridPoint_lt j
    | inr j => exact intervalGridPoint_lt j
  pairwise_disjoint := by
    intro i j hij
    have hne := finSumFinEquiv.symm.injective.ne hij
    unfold airyGridPoint
    cases hi : finSumFinEquiv.symm i <;> cases hj : finSumFinEquiv.symm j
    · exact intervalGrid_disjoint hst (fun h => hne (hi.trans ((congrArg Sum.inl h).trans hj.symm)))
    · rw [Set.disjoint_left]
      exact fun _ hx hy => (not_lt_of_ge (hx.2.trans ((intervalGridPoint_right_le hst _).trans
        (intervalGridPoint_left_le (airyGrid_cutoff_le t k) _)))) hy.1
    · rw [Set.disjoint_left]
      exact fun _ hx hy => (not_lt_of_ge (hy.2.trans ((intervalGridPoint_right_le hst _).trans
        (intervalGridPoint_left_le (airyGrid_cutoff_le t k) _)))) hx.1
    · exact intervalGrid_disjoint (airyGrid_cutoff_le t k)
        (fun h => hne (hi.trans ((congrArg Sum.inr h).trans hj.symm)))

theorem airyRefiningGrid_aligned {s t : ℝ} (hst : s ≤ t) (k : ℕ)
    (i : Fin (airyGridSize s t k)) :
    (airyRefiningGrid hst k).right i ≤ t ∨ t ≤ (airyRefiningGrid hst k).left i := by
  change airyGridPoint s t k i 1 ≤ t ∨ t ≤ airyGridPoint s t k i 0
  unfold airyGridPoint
  cases finSumFinEquiv.symm i with
  | inl j => exact Or.inl (intervalGridPoint_right_le hst j)
  | inr j => exact Or.inr (intervalGridPoint_left_le (airyGrid_cutoff_le t k) j)

theorem airyRefiningGrid_mesh {s t : ℝ} (hst : s ≤ t) (k : ℕ)
    (i : Fin (airyGridSize s t k)) :
    (airyRefiningGrid hst k).right i - (airyRefiningGrid hst k).left i ≤ 1 / ((k : ℝ) + 1) := by
  change airyGridPoint s t k i 1 - airyGridPoint s t k i 0 ≤ _
  unfold airyGridPoint
  cases finSumFinEquiv.symm i with
  | inl j => exact intervalGridPoint_mesh j
  | inr j => exact intervalGridPoint_mesh j

theorem airyRefiningGrid_covers {s t x : ℝ} (hst : s ≤ t) (k : ℕ)
    (hx : x ∈ Ioc s (t + (k : ℝ) + 1)) :
    ∃ i, x ∈ Ioc ((airyRefiningGrid hst k).left i) ((airyRefiningGrid hst k).right i) := by
  by_cases hxt : x ≤ t
  · obtain ⟨i, hi⟩ := intervalGrid_covers hst k (x := x) ⟨hx.1, hxt⟩
    refine ⟨finSumFinEquiv (Sum.inl i), ?_⟩
    change x ∈ Ioc (airyGridPoint s t k _ 0) (airyGridPoint s t k _ 1)
    simpa only [airyGridPoint, Equiv.symm_apply_apply, Sum.elim_inl, Nat.add_zero] using hi
  · obtain ⟨i, hi⟩ := intervalGrid_covers (airyGrid_cutoff_le t k) k ⟨lt_of_not_ge hxt, hx.2⟩
    refine ⟨finSumFinEquiv (Sum.inr i), ?_⟩
    change x ∈ Ioc (airyGridPoint s t k _ 0) (airyGridPoint s t k _ 1)
    simpa only [airyGridPoint, Equiv.symm_apply_apply, Sum.elim_inr, Nat.add_zero] using hi

end KPZDirectedLandscape.Airy
