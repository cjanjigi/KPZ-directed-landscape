module

public import Mathlib.LinearAlgebra.Matrix.PosDef
import KPZDirectedLandscape.Airy.MatrixBounds.DeterminantOrder
import Mathlib.Analysis.Matrix.Order
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.MeasureTheory.MeasurableSpace.Defs

/-!
# Complementary determinants under diagonal compression

The Sylvester determinant identity moves the diagonal projection between
two copies of the matrix square root. In that position the positive-semidefinite
gap is a congruence of the complementary projection.
-/

public section

open Filter MeasureTheory Set Matrix
open scoped BigOperators ENNReal Topology MatrixOrder Matrix.Norms.L2Operator

namespace KPZDirectedLandscape.Airy

/-- Removing coordinates by a diagonal projection increases the complementary
determinant of a positive contraction. -/
theorem det_one_sub_le_det_one_sub_diagonal_compression {n : ℕ}
    (M : Matrix (Fin n) (Fin n) ℝ) (hM : M.PosSemidef) (h1M : (1 - M).PosSemidef)
    (S : Finset (Fin n)) :
    let D : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal (fun i => if i ∈ S then 1 else 0)
    (1 - M).det ≤ (1 - D * M * D).det := by
  dsimp only
  let d : Fin n → ℝ := fun i => if i ∈ S then 1 else 0
  let D := diagonal d
  change (1 - M).det ≤ (1 - D * M * D).det
  have hDD : D * D = D := by
    change diagonal d * diagonal d = diagonal d
    rw [diagonal_mul_diagonal]
    congr 1
    funext i
    by_cases hi : i ∈ S <;> simp [d, hi]
  have hDstar : Dᴴ = D := by
    change (diagonal d)ᴴ = diagonal d
    rw [diagonal_conjTranspose, star_trivial]
  have h1D : (1 - D).PosSemidef := by
    change (1 - diagonal d).PosSemidef
    rw [← diagonal_one (n := Fin n) (α := ℝ), diagonal_sub, posSemidef_diagonal_iff]
    intro i
    by_cases hi : i ∈ S <;> simp [d, hi]
  let Q := CFC.sqrt M
  have hQ : Q.PosSemidef := (CFC.sqrt_nonneg M).posSemidef
  have hQQ : Q * Q = M := by
    simpa only [pow_two] using CFC.sq_sqrt M hM.nonneg
  have hgap : (M - Q * D * Q).PosSemidef := by
    simpa only [hQ.isHermitian.eq, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hQQ] using
      h1D.conjTranspose_mul_mul_same Q
  have hdiff : ((1 - Q * D * Q) - (1 - M)).PosSemidef := by
    rwa [sub_sub_sub_cancel_left]
  have h1QDQ : (1 - Q * D * Q).PosSemidef := by
    simpa only [sub_add_cancel] using hdiff.add h1M
  have hleft : (D * Q) * (Q * D) = D * M * D := by
    rw [← hQQ]
    simp only [Matrix.mul_assoc]
  have hright : (Q * D) * (D * Q) = Q * D * Q := by
    rw [← Matrix.mul_assoc, Matrix.mul_assoc Q D D, hDD]
  have hstar : (D * Q)ᴴ = Q * D := by
    rw [conjTranspose_mul, hQ.isHermitian.eq, hDstar]
  calc
    (1 - M).det ≤ (1 - Q * D * Q).det := airy_det_le_det_of_posSemidef_sub h1M h1QDQ hdiff
    _ = (1 - D * M * D).det := by
      simpa only [hstar, hleft, hright] using
        (det_one_sub_mul_comm (D * Q) (D * Q)ᴴ).symm

end KPZDirectedLandscape.Airy
