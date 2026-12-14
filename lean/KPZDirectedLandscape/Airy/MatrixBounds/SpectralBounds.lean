module

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.MeasureTheory.MeasurableSpace.Defs

/-!
# Determinant bounds for positive contractions

The eigenvalues of a positive contraction lie in `[0, 1]`. The same
orthonormal basis diagonalizes its complement, reducing the trace bounds
to inequalities for a finite product.
-/

public section

open Filter MeasureTheory Set Matrix
open scoped BigOperators ENNReal Topology

namespace KPZDirectedLandscape.Airy

private theorem matrix_eigenvalues_le_one {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.IsHermitian) (h1M : (1 - M).PosSemidef) (i : Fin n) :
    hM.eigenvalues i ≤ 1 := by
  let v : Fin n → ℝ := ⇑(hM.eigenvectorBasis i)
  have heig : M *ᵥ v = hM.eigenvalues i • v := hM.mulVec_eigenvectorBasis i
  have hunit : star v ⬝ᵥ v = 1 := by
    change star ⇑(hM.eigenvectorBasis i) ⬝ᵥ ⇑(hM.eigenvectorBasis i) = 1
    rw [dotProduct_comm, ← EuclideanSpace.inner_eq_star_dotProduct, inner_self_eq_norm_sq_to_K,
      hM.eigenvectorBasis.orthonormal.1 i, RCLike.ofReal_one, one_pow]
  have h := h1M.dotProduct_mulVec_nonneg v
  rw [sub_mulVec, one_mulVec, heig, dotProduct_sub, dotProduct_smul,
    hunit, smul_eq_mul, mul_one] at h
  exact sub_nonneg.mp h

private theorem matrix_det_one_sub_eq_prod {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.IsHermitian) :
    (1 - M).det = ∏ i, (1 - hM.eigenvalues i) := by
  let U := hM.eigenvectorUnitary
  let C := Unitary.conjStarAlgAut ℝ (Matrix (Fin n) (Fin n) ℝ) U
  have hdiag : M = C (diagonal hM.eigenvalues) := hM.spectral_theorem
  have hcomp : 1 - M = C (diagonal fun i => 1 - hM.eigenvalues i) := by
    calc
      1 - M = 1 - C (diagonal hM.eigenvalues) := congrArg (1 - ·) hdiag
      _ = C (diagonal fun i => 1 - hM.eigenvalues i) := by
        rw [← diagonal_sub (fun _ => 1) hM.eigenvalues, map_sub, diagonal_one, map_one]
  rw [hcomp]
  change (Unitary.conjStarAlgAut ℝ _ U _).det = _
  rw [Unitary.conjStarAlgAut_apply, det_mul_comm, ← Matrix.mul_assoc,
    Unitary.coe_star_mul_self, Matrix.one_mul, det_diagonal]

private theorem matrix_one_sub_sum_le_prod {ι : Type*} (s : Finset ι) (x : ι → ℝ)
    (hx₀ : ∀ i, 0 ≤ x i) (hx₁ : ∀ i, x i ≤ 1) :
    1 - ∑ i ∈ s, x i ≤ ∏ i ∈ s, (1 - x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi]
    have hs : 0 ≤ ∑ j ∈ s, x j := Finset.sum_nonneg fun j _ => hx₀ j
    calc
      1 - (x i + ∑ j ∈ s, x j) ≤ (1 - x i) * (1 - ∑ j ∈ s, x j) := by
        have hcross := mul_nonneg (hx₀ i) hs
        nlinarith only [hcross]
      _ ≤ (1 - x i) * ∏ j ∈ s, (1 - x j) :=
        mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr (hx₁ i))

/-- The determinant of a positive contraction is at most one. -/
theorem airy_posSemidef_det_le_one {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.PosSemidef) (h1M : (1 - M).PosSemidef) : M.det ≤ 1 := by
  rw [hM.isHermitian.det_eq_prod_eigenvalues]
  change (∏ i : Fin n, hM.isHermitian.eigenvalues i) ≤ 1
  exact Finset.prod_le_one₀ (fun i _ => hM.eigenvalues_nonneg i)
    (fun i _ => matrix_eigenvalues_le_one hM.isHermitian h1M i)

/-- The complementary determinant lies between the truncated linear trace bound
and the exponential trace bound. -/
theorem det_one_sub_trace_bounds {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (hM : M.PosSemidef) (h1M : (1 - M).PosSemidef) :
    max 0 (1 - M.trace) ≤ (1 - M).det ∧ (1 - M).det ≤ Real.exp (-M.trace) := by
  let x := hM.isHermitian.eigenvalues
  have hx₀ (i : Fin n) : 0 ≤ x i := hM.eigenvalues_nonneg i
  have hx₁ (i : Fin n) : x i ≤ 1 := matrix_eigenvalues_le_one hM.isHermitian h1M i
  have htrace : M.trace = ∑ i, x i := hM.isHermitian.trace_eq_sum_eigenvalues
  have hdet : (1 - M).det = ∏ i, (1 - x i) := matrix_det_one_sub_eq_prod hM.isHermitian
  constructor
  · refine max_le h1M.det_nonneg ?_
    rw [htrace, hdet]
    exact matrix_one_sub_sum_le_prod Finset.univ x hx₀ hx₁
  · rw [htrace, hdet]
    calc
      ∏ i, (1 - x i) ≤ ∏ i, Real.exp (-x i) :=
        Finset.prod_le_prod₀ (fun i _ => sub_nonneg.mpr (hx₁ i))
          (fun i _ => Real.one_sub_le_exp_neg (x i))
      _ = Real.exp (-(∑ i, x i)) := by rw [← Finset.sum_neg_distrib, Real.exp_sum]

end KPZDirectedLandscape.Airy
