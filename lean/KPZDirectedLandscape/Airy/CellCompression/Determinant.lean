module

public import KPZDirectedLandscape.Airy.CellCompression.CellKernel
public import Mathlib.LinearAlgebra.Matrix.Trace
import KPZDirectedLandscape.Airy.MatrixBounds.DiagonalCompression
import KPZDirectedLandscape.Fredholm.FiniteRank.Determinant
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
The finite-rank pairing matrix gives the Fredholm determinant and the diagonal integral.
An aligned threshold deletes exactly the cells below it.
-/

public section

open Filter MeasureTheory Set Matrix
open scoped BigOperators ENNReal Topology

namespace KPZDirectedLandscape.Airy

variable {s : ℝ} {n : ℕ}

private noncomputable def airyCellPairing (P : AiryCellPartition s n) (t : ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => ∫ x in Ioi t,
    airyCellBasis P i x * (∑ k, airyCellBasis P k x * airyCellMatrix P k j)

private theorem detOneSub_airyCellFredholmKernel_eq_pairing
    (P : AiryCellPartition s n) (t : ℝ) :
    Fredholm.detOneSub (airyCellFredholmKernel P t) = (1 - airyCellPairing P t).det :=
  Fredholm.detOneSub_finiteRankKernel _ _ (integrable_airyCellKernel_cross P t)

private theorem airyCellPairing_apply_aligned (P : AiryCellPartition s n) (t : ℝ)
    (h : ∀ i, P.right i ≤ t ∨ t ≤ P.left i) (i j : Fin n) :
    airyCellPairing P t i j = (if t ≤ P.left i then 1 else 0) * airyCellMatrix P i j := by
  change (∫ x in Ioi t, airyCellBasis P i x *
    (∑ k, airyCellBasis P k x * airyCellMatrix P k j)) = _
  simp_rw [Finset.mul_sum, ← mul_assoc]
  rw [integral_finsetSum _ (fun k _ => (integrable_airyCellBasis_mul P t i k).mul_const _),
    Finset.sum_eq_single i]
  · rw [integral_mul_const, integral_airyCellBasis_mul_aligned P t h]
    simp only [true_and]
  · intro k _ hki
    rw [integral_mul_const, integral_airyCellBasis_mul_aligned P t h,
      ite_eq_right (fun hk => hki hk.1.symm), zero_mul]
  · simp only [Finset.mem_univ, not_true_eq_false, false_implies]

private theorem airyCellPairing_eq_matrix (P : AiryCellPartition s n) :
    airyCellPairing P s = airyCellMatrix P := by
  ext i j
  rw [airyCellPairing_apply_aligned P s (fun k => Or.inr (P.threshold_le_left k)),
    ite_eq_left (P.threshold_le_left i), one_mul]

theorem detOneSub_airyCellFredholmKernel {s : ℝ} {n : ℕ} (P : AiryCellPartition s n) :
    Fredholm.detOneSub (airyCellFredholmKernel P s) = (1 - airyCellMatrix P).det := by
  rw [detOneSub_airyCellFredholmKernel_eq_pairing, airyCellPairing_eq_matrix]

theorem integral_airyCellKernel_diag {s : ℝ} {n : ℕ} (P : AiryCellPartition s n) :
    IntegrableOn (fun x => airyCellKernel P x x) (Ioi s) ∧
      (∫ x in Ioi s, airyCellKernel P x x) = (airyCellMatrix P).trace := by
  have hdiag (x : ℝ) : airyCellKernel P x x =
      ∑ j, airyCellBasis P j x * (∑ i, airyCellBasis P i x * airyCellMatrix P i j) := by
    dsimp only [airyCellKernel, Fredholm.finiteRankKernel]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  have hcross (j : Fin n) := integrable_airyCellKernel_cross P s j j
  simp_rw [hdiag]
  refine ⟨integrable_finsetSum _ fun j _ => hcross j, ?_⟩
  rw [integral_finsetSum _ (fun j _ => hcross j)]
  change (airyCellPairing P s).trace = _
  rw [airyCellPairing_eq_matrix]

theorem detOneSub_airyCellFredholmKernel_le_of_aligned {s t : ℝ} {n : ℕ}
    (P : AiryCellPartition s n) (h : ∀ i, P.right i ≤ t ∨ t ≤ P.left i) :
    Fredholm.detOneSub (airyCellFredholmKernel P s) ≤
      Fredholm.detOneSub (airyCellFredholmKernel P t) := by
  classical
  let S : Finset (Fin n) := Finset.univ.filter fun i => t ≤ P.left i
  let d : Fin n → ℝ := fun i => if i ∈ S then 1 else 0
  let D := diagonal d
  let M := airyCellMatrix P
  have hpair : airyCellPairing P t = D * M := by
    ext i j
    rw [airyCellPairing_apply_aligned P t h, diagonal_mul]
    simp only [d, S, Finset.mem_filter, Finset.mem_univ, true_and, M]
  have hD : D * D = D := by
    change diagonal d * diagonal d = diagonal d
    rw [diagonal_mul_diagonal]
    congr 1
    funext i
    by_cases hi : i ∈ S
    · simp only [d, hi, ite_true, one_mul]
    · simp only [d, hi, ite_false, zero_mul]
  have hdet : (1 - D * M * D).det = (1 - D * M).det := by
    rw [det_one_sub_mul_comm (D * M) D, ← Matrix.mul_assoc, hD]
  obtain ⟨hM, h1M⟩ := airyCellMatrix_posSemidef P
  rw [detOneSub_airyCellFredholmKernel, detOneSub_airyCellFredholmKernel_eq_pairing, hpair, ← hdet]
  exact det_one_sub_le_det_one_sub_diagonal_compression M hM h1M S

end KPZDirectedLandscape.Airy
