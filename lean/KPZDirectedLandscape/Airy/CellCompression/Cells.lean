module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.Real.Sqrt

/-! Normalized half-open cells and their Gram matrix on aligned half-lines. -/

public section

open Filter MeasureTheory Set
open scoped BigOperators ENNReal Topology

namespace KPZDirectedLandscape.Airy

/-- Pairwise disjoint positive-length cells contained in the half-line above `s`. -/
structure AiryCellPartition (s : ℝ) (n : ℕ) where
  left : Fin n → ℝ
  right : Fin n → ℝ
  threshold_le_left : ∀ i, s ≤ left i
  left_lt_right : ∀ i, left i < right i
  pairwise_disjoint : Pairwise (fun i j => Disjoint (Ioc (left i) (right i)) (Ioc (left j) (right j)))

/-- The normalized indicator of one cell. -/
@[expose] noncomputable def airyCellBasis {s : ℝ} {n : ℕ} (P : AiryCellPartition s n)
    (i : Fin n) : ℝ → ℝ :=
  (Ioc (P.left i) (P.right i)).indicator (fun _ => (Real.sqrt (P.right i - P.left i))⁻¹)

variable {s : ℝ} {n : ℕ} (P : AiryCellPartition s n)

theorem airyCell_subset_halfLine (i : Fin n) :
    Ioc (P.left i) (P.right i) ⊆ Ioi s :=
  fun _ hx => (P.threshold_le_left i).trans_lt hx.1

theorem airyCellBasis_eq_zero_of_ne {i j : Fin n} {x : ℝ} (hij : i ≠ j)
    (hx : x ∈ Ioc (P.left j) (P.right j)) : airyCellBasis P i x = 0 :=
  indicator_of_notMem (fun hi => Set.disjoint_left.mp (P.pairwise_disjoint hij) hi hx) _

theorem memLp_airyCellBasis (t : ℝ) (i : Fin n) :
    MemLp (airyCellBasis P i) 2 (volume.restrict (Ioi t)) := by
  refine memLp_indicator_const _ measurableSet_Ioc _ (Or.inr ?_)
  exact ne_top_of_le_ne_top (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
    (Measure.restrict_le_self _)

private theorem airyCellBasis_mul_eq (i j : Fin n) :
    (fun x => airyCellBasis P i x * airyCellBasis P j x) =
      if i = j then (Ioc (P.left i) (P.right i)).indicator
        (fun _ => ((Real.sqrt (P.right i - P.left i))⁻¹)^2) else 0 := by
  funext x
  by_cases hij : i = j
  · subst j
    rw [ite_eq_left rfl]
    by_cases hx : x ∈ Ioc (P.left i) (P.right i)
    · simp only [airyCellBasis, indicator_of_mem hx, pow_two]
    · simp only [airyCellBasis, indicator_of_notMem hx, mul_zero]
  · rw [ite_eq_right hij, Pi.zero_apply]
    by_cases hx : x ∈ Ioc (P.left j) (P.right j)
    · rw [airyCellBasis_eq_zero_of_ne P hij hx, zero_mul]
    · simp only [airyCellBasis, indicator_of_notMem hx, mul_zero]

theorem integrable_airyCellBasis_mul (t : ℝ) (i j : Fin n) :
    Integrable (fun x => airyCellBasis P i x * airyCellBasis P j x)
      (volume.restrict (Ioi t)) :=
  (memLp_airyCellBasis P t i).integrable_mul (memLp_airyCellBasis P t j)

private theorem integral_airyCellBasis_sq_of_le (t : ℝ) (i : Fin n) (ht : t ≤ P.left i) :
    (∫ x in Ioi t, airyCellBasis P i x * airyCellBasis P i x) = 1 := by
  have hlen : 0 < P.right i - P.left i := sub_pos.mpr (P.left_lt_right i)
  have hsubset : Ioc (P.left i) (P.right i) ⊆ Ioi t := fun _ hx => ht.trans_lt hx.1
  rw [airyCellBasis_mul_eq, ite_eq_left rfl, integral_indicator measurableSet_Ioc,
    Measure.restrict_restrict_of_subset hsubset, integral_const, Measure.real,
    Measure.restrict_apply_univ, Real.volume_Ioc, ENNReal.toReal_ofReal hlen.le, smul_eq_mul,
    inv_pow, Real.sq_sqrt hlen.le, mul_inv_cancel₀ hlen.ne']

theorem integral_airyCellBasis_mul_aligned (t : ℝ)
    (h : ∀ i, P.right i ≤ t ∨ t ≤ P.left i) (i j : Fin n) :
    (∫ x in Ioi t, airyCellBasis P i x * airyCellBasis P j x) =
      if i = j ∧ t ≤ P.left i then 1 else 0 := by
  by_cases hij : i = j
  · subst j
    rcases h i with hcut | hkeep
    · have hnot : ¬ t ≤ P.left i :=
        not_le.mpr ((P.left_lt_right i).trans_le hcut)
      rw [ite_eq_right (fun hi => hnot hi.2)]
      calc
        _ = ∫ _ : ℝ in Ioi t, (0 : ℝ) := by
          apply integral_congr_ae
          filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with x hx
          have hx' : x ∉ Ioc (P.left i) (P.right i) :=
            fun hxi => (not_lt_of_ge (hxi.2.trans hcut)) hx
          simp only [airyCellBasis, indicator_of_notMem hx', mul_zero]
        _ = 0 := integral_zero _ _
    · rw [ite_eq_left ⟨rfl, hkeep⟩, integral_airyCellBasis_sq_of_le P t i hkeep]
  · rw [ite_eq_right (fun hi => hij hi.1), airyCellBasis_mul_eq, ite_eq_right hij]
    exact integral_zero _ _

theorem integral_airyCellBasis_mul (i j : Fin n) :
    (∫ x in Ioi s, airyCellBasis P i x * airyCellBasis P j x) = if i = j then 1 else 0 := by
  rw [integral_airyCellBasis_mul_aligned P s (fun k => Or.inr (P.threshold_le_left k))]
  simp only [P.threshold_le_left i, and_true]

end KPZDirectedLandscape.Airy
