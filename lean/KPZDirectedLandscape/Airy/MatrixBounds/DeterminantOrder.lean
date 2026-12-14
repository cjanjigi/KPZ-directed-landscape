module

public import Mathlib.LinearAlgebra.Matrix.PosDef
import KPZDirectedLandscape.Airy.MatrixBounds.SpectralBounds
import Mathlib.Analysis.Matrix.Order
import Mathlib.MeasureTheory.MeasurableSpace.Defs
import Mathlib.Topology.Instances.Matrix

/-!
# Determinant monotonicity in the positive-semidefinite order

An inverse square root normalizes the larger positive definite matrix to
the identity. Adding a positive multiple of the identity and taking its
coefficient to zero extends the comparison to singular matrices.
-/

public section

open Filter MeasureTheory Set Matrix
open scoped BigOperators ENNReal Topology MatrixOrder Matrix.Norms.L2Operator

namespace KPZDirectedLandscape.Airy

private theorem matrix_det_le_of_posDef {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosSemidef) (hB : B.PosDef) (hgap : (B - A).PosSemidef) :
    A.det ≤ B.det := by
  let Q := CFC.sqrt B
  let R := Q⁻¹
  have hQ : Q.PosSemidef := (CFC.sqrt_nonneg B).posSemidef
  have hQQ : Q * Q = B := by
    simpa only [pow_two] using CFC.sq_sqrt B hB.posSemidef.nonneg
  have hdetQ : IsUnit Q.det := by
    apply isUnit_iff_ne_zero.mpr
    intro hz
    have hdet := congrArg Matrix.det hQQ
    rw [Matrix.det_mul, hz, zero_mul] at hdet
    exact hB.det_pos.ne' hdet.symm
  have hQR : Q * R = 1 := Q.mul_nonsing_inv hdetQ
  have hRQ : R * Q = 1 := Q.nonsing_inv_mul hdetQ
  have hR : Rᴴ = R := hQ.inv.isHermitian.eq
  have hnormalize : R * B * R = 1 := by
    rw [← hQQ, ← Matrix.mul_assoc R Q Q, hRQ, Matrix.one_mul, hQR]
  let C := R * A * R
  have hC : C.PosSemidef := by
    simpa only [hR] using hA.conjTranspose_mul_mul_same R
  have h1C : (1 - C).PosSemidef := by
    have h := hgap.conjTranspose_mul_mul_same R
    rwa [hR, Matrix.mul_sub, Matrix.sub_mul, hnormalize] at h
  have hCdet : C.det ≤ 1 := airy_posSemidef_det_le_one hC h1C
  have hrecover : Q * C * Q = A := by
    calc
      Q * C * Q = (Q * R) * A * (R * Q) := by
        dsimp only [C]
        simp only [Matrix.mul_assoc]
      _ = A := by rw [hQR, hRQ, Matrix.one_mul, Matrix.mul_one]
  have hdetB : Q.det * Q.det = B.det := by rw [← Matrix.det_mul, hQQ]
  have hdetA : A.det = C.det * B.det := by
    calc
      A.det = (Q * C * Q).det := congrArg Matrix.det hrecover.symm
      _ = C.det * (Q.det * Q.det) := by
        rw [Matrix.det_mul, Matrix.det_mul, mul_assoc, mul_left_comm]
      _ = C.det * B.det := by rw [hdetB]
  rw [hdetA]
  exact mul_le_of_le_one_left hB.det_pos.le hCdet

/-- The determinant is monotone across a positive-semidefinite difference
between positive-semidefinite matrices. -/
theorem airy_det_le_det_of_posSemidef_sub {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) (hgap : (B - A).PosSemidef) :
    A.det ≤ B.det := by
  let regularized (ε : ℝ) := B + ε • (1 : Matrix (Fin n) (Fin n) ℝ)
  have hcont : Continuous fun ε => (regularized ε).det :=
    (continuous_const.add (continuous_id.smul continuous_const)).matrix_det
  have htend : Tendsto (fun ε => (regularized ε).det) (𝓝[>] (0 : ℝ)) (𝓝 B.det) := by
    have h : Tendsto (fun ε => (regularized ε).det) (𝓝[>] (0 : ℝ))
        (𝓝 (regularized 0).det) := hcont.continuousWithinAt
    simpa only [regularized, zero_smul, add_zero] using h
  apply ge_of_tendsto htend
  filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ)) (a := 0)] with ε hε
  have hεI : (ε • (1 : Matrix (Fin n) (Fin n) ℝ)).PosDef := PosDef.one.smul hε
  have hreg : (regularized ε).PosDef := PosDef.posSemidef_add hB hεI
  have hregGap : (regularized ε - A).PosSemidef := by
    change (B + ε • (1 : Matrix (Fin n) (Fin n) ℝ) - A).PosSemidef
    rw [add_sub_right_comm]
    exact hgap.add hεI.posSemidef
  exact matrix_det_le_of_posDef hA hreg hregGap

end KPZDirectedLandscape.Airy
