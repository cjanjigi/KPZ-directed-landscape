module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Pi

/-! Integration with one independent variable per matrix row, as used in `ls:727`.
The row-by-row integration also appears in Forrester (arXiv:1806.10411v1, §2.2, p. 4). -/

public section

open MeasureTheory

namespace KPZDirectedLandscape.Fredholm

private theorem det_rows_expansion {𝕜 : Type*} [CommRing 𝕜] {k : ℕ}
    (M : Matrix (Fin k) (Fin k) 𝕜) :
    M.det = ∑ σ : Equiv.Perm (Fin k), ((Equiv.Perm.sign σ : ℤ) : 𝕜) * ∏ i, M i (σ i) := by
  rw [← Matrix.det_transpose M, Matrix.det_apply']
  simp only [Matrix.transpose_apply]

/-- The determinant of integrable row entries is integrable on the product space, and its
integral is the determinant of their integrals. -/
theorem integral_det_rows_eq_det_integral {𝕜 : Type*} [RCLike 𝕜] {k : ℕ}
    {X : Fin k → Type*} [∀ i, MeasurableSpace (X i)]
    (μ : ∀ i, Measure (X i)) [∀ i, SigmaFinite (μ i)]
    (f : ∀ i, X i → Fin k → 𝕜)
    (hf : ∀ i j, Integrable (fun x => f i x j) (μ i)) :
    let d := fun z : ∀ i, X i => (Matrix.of fun i j => f i (z i) j).det
    Integrable d (Measure.pi μ) ∧
      (∫ z, d z ∂Measure.pi μ) = (Matrix.of fun i j => ∫ x, f i x j ∂(μ i)).det := by
  classical
  let term (σ : Equiv.Perm (Fin k)) (z : ∀ i, X i) : 𝕜 :=
    ((Equiv.Perm.sign σ : ℤ) : 𝕜) * ∏ i, f i (z i) (σ i)
  have hterm (σ : Equiv.Perm (Fin k)) : Integrable (term σ) (Measure.pi μ) :=
    (Integrable.fintype_prod_dep (fun i => hf i (σ i))).const_mul _
  have hexpand : (fun z : ∀ i, X i => (Matrix.of fun i j => f i (z i) j).det) =
      fun z => ∑ σ, term σ z := by
    funext z
    exact det_rows_expansion _
  dsimp only
  rw [hexpand]
  refine ⟨integrable_finsetSum Finset.univ (fun σ _ => hterm σ), ?_⟩
  rw [integral_finsetSum Finset.univ (fun σ _ => hterm σ), det_rows_expansion]
  refine Finset.sum_congr rfl (fun σ _ => ?_)
  exact (integral_const_mul _ _).trans
    (congrArg (((Equiv.Perm.sign σ : ℤ) : 𝕜) * ·)
      (integral_fintype_prod_eq_prod (μ := μ) (fun i x => f i x (σ i))))

end KPZDirectedLandscape.Fredholm

end
