module

public import KPZDirectedLandscape.Airy.CellCompression.Cells
public import KPZDirectedLandscape.Airy.Gram.Kernel
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Measure.Prod
import KPZDirectedLandscape.Airy.QuadraticForm.HalfLineClosure
import KPZDirectedLandscape.Airy.QuadraticForm.ProductEstimates
import Mathlib.MeasureTheory.Integral.Prod

/-! The Airy quadratic-form bounds give a positive contraction on the span of the cells. -/

public section

open Filter MeasureTheory Set Matrix
open scoped BigOperators ENNReal Topology

namespace KPZDirectedLandscape.Airy

/-- The matrix of Airy kernel pairings of the normalized cell indicators. -/
@[expose] noncomputable def airyCellMatrix {s : ℝ} {n : ℕ} (P : AiryCellPartition s n) :
    Matrix (Fin n) (Fin n) ℝ :=
  let μ : Measure ℝ := volume.restrict (Ioi s)
  Matrix.of fun i j => ∫ p, airyCellBasis P i p.1 * airyGramKernel p.1 p.2 *
    airyCellBasis P j p.2 ∂(μ.prod μ)

variable {s : ℝ} {n : ℕ} (P : AiryCellPartition s n)

private theorem airyCellMatrix_isHermitian : (airyCellMatrix P).IsHermitian := by
  apply isHermitian_iff_isSymm.mpr
  ext i j
  let μ : Measure ℝ := volume.restrict (Ioi s)
  change (∫ p : ℝ × ℝ, airyCellBasis P j p.1 * airyGramKernel p.1 p.2 *
      airyCellBasis P i p.2 ∂(μ.prod μ)) =
    ∫ p : ℝ × ℝ, airyCellBasis P i p.1 * airyGramKernel p.1 p.2 *
      airyCellBasis P j p.2 ∂(μ.prod μ)
  rw [← integral_prod_swap (fun p : ℝ × ℝ => airyCellBasis P i p.1 *
    airyGramKernel p.1 p.2 * airyCellBasis P j p.2)]
  apply integral_congr_ae
  filter_upwards with p
  change _ = airyCellBasis P i p.2 * airyGramKernel p.2 p.1 * airyCellBasis P j p.1
  rw [airyGramKernel_comm p.2 p.1]
  ring

private noncomputable def airyCellCombination (a : Fin n → ℝ) (x : ℝ) : ℝ :=
  ∑ i, a i * airyCellBasis P i x

private theorem memLp_airyCellCombination (a : Fin n → ℝ) :
    MemLp (airyCellCombination P a) 2 (volume.restrict (Ioi s)) :=
  memLp_finsetSum Finset.univ fun i _ => (memLp_airyCellBasis P s i).const_mul (a i)

private theorem norm_sq_airyCellCombination (a : Fin n → ℝ) :
    ‖(memLp_airyCellCombination P a).toLp (airyCellCombination P a)‖ ^ 2 = a ⬝ᵥ a := by
  rw [airyForm_sq_norm_toLp]
  let μ : Measure ℝ := volume.restrict (Ioi s)
  let f (i j : Fin n) (x : ℝ) := (a i * a j) * (airyCellBasis P i x * airyCellBasis P j x)
  have hf (i j : Fin n) : Integrable (f i j) μ :=
    (integrable_airyCellBasis_mul P s i j).const_mul _
  calc
    _ = ∫ x, ∑ i, ∑ j, f i j x ∂μ := by
      apply integral_congr_ae
      filter_upwards with x
      rw [Real.norm_eq_abs, sq_abs, pow_two]
      unfold airyCellCombination
      rw [Finset.sum_mul]
      simp_rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      dsimp [f]
      ring
    _ = ∑ i, ∑ j, ∫ x, f i j x ∂μ := by
      rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => hf i j)]
      congr 1
      funext i
      exact integral_finsetSum _ (fun j _ => hf i j)
    _ = a ⬝ᵥ a := by
      unfold dotProduct
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_eq_single i]
      · simp only [f, integral_const_mul, μ, integral_airyCellBasis_mul, ite_true, mul_one]
      · intro j _ hij
        simp only [f, integral_const_mul, μ, integral_airyCellBasis_mul,
          ite_eq_right (Ne.symm hij), mul_zero]
      · simp only [Finset.mem_univ, not_true_eq_false, false_implies]

private theorem airyCellMatrix_quadratic_eq (a : Fin n → ℝ) :
    a ⬝ᵥ (airyCellMatrix P *ᵥ a) =
      ∫ p : ℝ × ℝ, airyCellCombination P a p.1 * airyGramKernel p.1 p.2 *
        airyCellCombination P a p.2 ∂((volume.restrict (Ioi s)).prod (volume.restrict (Ioi s))) := by
  let μ : Measure ℝ := volume.restrict (Ioi s)
  let f (i j : Fin n) (p : ℝ × ℝ) :=
    (a i * a j) * (airyCellBasis P i p.1 * airyGramKernel p.1 p.2 * airyCellBasis P j p.2)
  have hf (i j : Fin n) : Integrable (f i j) (μ.prod μ) :=
    (airyForm_integrable_pair s (memLp_airyCellBasis P s i) (memLp_airyCellBasis P s j)).const_mul _
  calc
    _ = ∑ i, ∑ j, ∫ p, f i j p ∂(μ.prod μ) := by
      simp only [mulVec, dotProduct, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      rw [show (∫ p, f i j p ∂(μ.prod μ)) = (a i * a j) * airyCellMatrix P i j from
        integral_const_mul _ _]
      ring
    _ = ∫ p, ∑ i, ∑ j, f i j p ∂(μ.prod μ) := by
      rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => hf i j)]
      congr 1
      funext i
      exact (integral_finsetSum _ (fun j _ => hf i j)).symm
    _ = _ := by
      apply integral_congr_ae
      filter_upwards with p
      unfold airyCellCombination
      rw [Finset.sum_mul, Finset.sum_mul]
      simp_rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      dsimp [f]
      ring

theorem airyCellMatrix_posSemidef {s : ℝ} {n : ℕ} (P : AiryCellPartition s n) :
    (airyCellMatrix P).PosSemidef ∧ (1 - airyCellMatrix P).PosSemidef := by
  have h (a : Fin n → ℝ) : a ⬝ᵥ (airyCellMatrix P *ᵥ a) ∈ Icc 0 (a ⬝ᵥ a) := by
    rw [airyCellMatrix_quadratic_eq P a, ← norm_sq_airyCellCombination P a]
    exact (airyGramKernel_quadraticForm s (memLp_airyCellCombination P a)).2
  have hHerm := airyCellMatrix_isHermitian P
  refine ⟨.of_dotProduct_mulVec_nonneg hHerm ?_,
    .of_dotProduct_mulVec_nonneg (isHermitian_one.sub hHerm) ?_⟩
  · intro a
    rw [star_trivial]
    exact (h a).1
  · intro a
    rw [star_trivial, sub_mulVec, one_mulVec, dotProduct_sub, sub_nonneg]
    exact (h a).2

end KPZDirectedLandscape.Airy
