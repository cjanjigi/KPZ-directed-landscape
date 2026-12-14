module

public import KPZDirectedLandscape.Airy.Gram.Kernel
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Analysis.Matrix.PosDef

/-!
Every finite sample of the Airy Gram kernel is positive semidefinite.
Its quadratic form is the integral of a squared finite linear combination,
which also gives nonnegativity of the sampled determinants.
-/

public section

namespace KPZDirectedLandscape.Airy

open Filter MeasureTheory Set
open scoped BigOperators ENNReal Topology

private theorem airyGram_sample_integrable {n : ℕ} (x a : Fin n → ℝ) (i j : Fin n) :
    IntegrableOn (fun u => a i * (airyAi (x i + u) * airyAi (x j + u)) * a j)
      (Ioi (0 : ℝ)) :=
  ((integrableOn_airyAi_mul (x i) (x j)).const_mul (a i)).mul_const (a j)

private theorem airyGram_sample_sum_eq_integral {n : ℕ} (x a : Fin n → ℝ) :
    (∑ i, ∑ j, a i * airyGramKernel (x i) (x j) * a j) =
      ∫ u in Ioi (0 : ℝ), (∑ i, a i * airyAi (x i + u)) ^ 2 := by
  calc
    _ = ∑ i, ∑ j, ∫ u in Ioi (0 : ℝ),
        a i * (airyAi (x i + u) * airyAi (x j + u)) * a j := by
      simp only [airyGramKernel, integral_mul_const, integral_const_mul]
    _ = ∫ u in Ioi (0 : ℝ), ∑ i, ∑ j,
        a i * (airyAi (x i + u) * airyAi (x j + u)) * a j := by
      rw [integral_finsetSum]
      · refine Finset.sum_congr rfl fun i _ => ?_
        rw [integral_finsetSum _ (fun j _ => airyGram_sample_integrable x a i j)]
      · exact fun i _ => integrable_finsetSum _ fun j _ => airyGram_sample_integrable x a i j
    _ = _ := by
      refine integral_congr_ae (Eventually.of_forall fun u => ?_)
      dsimp only
      rw [pow_two, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring

theorem airyGramKernel_posSemidef {n : ℕ} (x : Fin n → ℝ) :
    (Matrix.of fun i j => airyGramKernel (x i) (x j)).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun a => ?_
  · ext i j
    simpa only [Matrix.conjTranspose_apply, Matrix.of_apply, star_trivial] using
      airyGramKernel_comm (x j) (x i)
  · simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, star_trivial, Finset.mul_sum,
      ← mul_assoc]
    rw [airyGram_sample_sum_eq_integral]
    exact integral_nonneg fun u => sq_nonneg _

/-- A determinant of any finite sample of the Airy Gram kernel is nonnegative. -/
theorem airyGramKernel_det_nonneg {n : ℕ} (x : Fin n → ℝ) :
    0 ≤ (Matrix.of fun i j => airyGramKernel (x i) (x j)).det :=
  (airyGramKernel_posSemidef x).det_nonneg

end KPZDirectedLandscape.Airy
