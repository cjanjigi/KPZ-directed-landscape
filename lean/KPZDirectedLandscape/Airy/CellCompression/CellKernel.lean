module

public import KPZDirectedLandscape.Airy.CellCompression.Matrix
public import KPZDirectedLandscape.Fredholm.FiniteRank.Admissible
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-! The finite-rank cell kernel is the Airy kernel averaged on each cell rectangle. -/

public section

open Filter MeasureTheory Set
open scoped BigOperators ENNReal Topology

namespace KPZDirectedLandscape.Airy

/-- The finite-rank Airy kernel associated to the normalized cells. -/
@[expose] noncomputable def airyCellKernel {s : ℝ} {n : ℕ} (P : AiryCellPartition s n) :
    ℝ → ℝ → ℝ :=
  Fredholm.finiteRankKernel
    (fun j x => ∑ i, airyCellBasis P i x * airyCellMatrix P i j)
    (airyCellBasis P)

variable {s : ℝ} {n : ℕ}

theorem integrable_airyGramKernel_cellAverage (P : AiryCellPartition s n) (i j : Fin n) :
    Integrable (fun p : ℝ × ℝ => airyGramKernel p.1 p.2)
      ((volume.restrict (Ioc (P.left i) (P.right i))).prod
        (volume.restrict (Ioc (P.left j) (P.right j)))) := by
  rw [Measure.prod_restrict]
  exact (continuous_airyGramKernel.continuousOn.integrableOn_compact
    (isCompact_Icc.prod isCompact_Icc)).mono_set
    (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)

private theorem airyCellMatrix_eq_scaled_average (P : AiryCellPartition s n) (i j : Fin n) :
    airyCellMatrix P i j =
      ((Real.sqrt (P.right i - P.left i))⁻¹ * (Real.sqrt (P.right j - P.left j))⁻¹) *
        ∫ p, airyGramKernel p.1 p.2 ∂((volume.restrict (Ioc (P.left i) (P.right i))).prod
          (volume.restrict (Ioc (P.left j) (P.right j)))) := by
  let μ : Measure ℝ := volume.restrict (Ioi s)
  let A := Ioc (P.left i) (P.right i)
  let B := Ioc (P.left j) (P.right j)
  let c := (Real.sqrt (P.right i - P.left i))⁻¹
  let d := (Real.sqrt (P.right j - P.left j))⁻¹
  let K : ℝ × ℝ → ℝ := fun p => airyGramKernel p.1 p.2
  have hA : MeasurableSet A := measurableSet_Ioc
  have hB : MeasurableSet B := measurableSet_Ioc
  change (∫ p : ℝ × ℝ, airyCellBasis P i p.1 * K p * airyCellBasis P j p.2 ∂(μ.prod μ)) =
    (c * d) * ∫ p, K p ∂((volume.restrict A).prod (volume.restrict B))
  calc
    _ = ∫ p, (A ×ˢ B).indicator (fun q => (c * d) * K q) p ∂(μ.prod μ) := by
      apply integral_congr_ae
      filter_upwards with p
      change A.indicator (fun _ => c) p.1 * K p * B.indicator (fun _ => d) p.2 = _
      by_cases hx : p.1 ∈ A
      · by_cases hy : p.2 ∈ B
        · rw [indicator_of_mem hx, indicator_of_mem hy, indicator_of_mem (show p ∈ A ×ˢ B from
            ⟨hx, hy⟩)]
          ring
        · rw [indicator_of_notMem hy, mul_zero,
            indicator_of_notMem (show p ∉ A ×ˢ B from fun hp => hy hp.2)]
      · rw [indicator_of_notMem hx, zero_mul, zero_mul,
          indicator_of_notMem (show p ∉ A ×ˢ B from fun hp => hx hp.1)]
    _ = _ := by
      rw [integral_indicator (hA.prod hB), ← Measure.prod_restrict,
        Measure.restrict_restrict_of_subset (airyCell_subset_halfLine P i),
        Measure.restrict_restrict_of_subset (airyCell_subset_halfLine P j), integral_const_mul]

theorem airyCellKernel_eq_average {s : ℝ} {n : ℕ} (P : AiryCellPartition s n)
    {i j : Fin n} {x y : ℝ} (hx : x ∈ Ioc (P.left i) (P.right i))
    (hy : y ∈ Ioc (P.left j) (P.right j)) :
    airyCellKernel P x y =
      (∫ p, airyGramKernel p.1 p.2 ∂((volume.restrict (Ioc (P.left i) (P.right i))).prod
        (volume.restrict (Ioc (P.left j) (P.right j))))) /
      ((P.right i - P.left i) * (P.right j - P.left j)) := by
  dsimp only [airyCellKernel, Fredholm.finiteRankKernel]
  rw [Finset.sum_eq_single j]
  · rw [Finset.sum_eq_single i]
    · rw [airyCellMatrix_eq_scaled_average P i j]
      simp only [airyCellBasis, indicator_of_mem hx, indicator_of_mem hy]
      have hsquare (k : Fin n) : ((Real.sqrt (P.right k - P.left k))⁻¹)^2 =
          (P.right k - P.left k)⁻¹ := by
        rw [inv_pow, Real.sq_sqrt (sub_nonneg.mpr (P.left_lt_right k).le)]
      rw [div_eq_mul_inv, mul_inv, ← hsquare i, ← hsquare j]
      ring
    · intro k _ hki
      rw [airyCellBasis_eq_zero_of_ne P hki hx, zero_mul]
    · simp only [Finset.mem_univ, not_true_eq_false, false_implies]
  · intro k _ hkj
    rw [airyCellBasis_eq_zero_of_ne P hkj hy, mul_zero]
  · simp only [Finset.mem_univ, not_true_eq_false, false_implies]

theorem airyCellKernel_eq_zero_of_not_mem {s : ℝ} {n : ℕ} (P : AiryCellPartition s n)
    {x y : ℝ}
    (h : (∀ i, x ∉ Ioc (P.left i) (P.right i)) ∨ (∀ j, y ∉ Ioc (P.left j) (P.right j))) :
    airyCellKernel P x y = 0 := by
  dsimp only [airyCellKernel, Fredholm.finiteRankKernel]
  rcases h with hx | hy
  · apply Finset.sum_eq_zero
    intro j _
    rw [Finset.sum_eq_zero (fun i _ => by
      simp only [airyCellBasis, indicator_of_notMem (hx i), zero_mul]), zero_mul]
  · exact Finset.sum_eq_zero fun j _ => by
      simp only [airyCellBasis, indicator_of_notMem (hy j), mul_zero]

theorem integrable_airyCellKernel_cross (P : AiryCellPartition s n) (t : ℝ) (i j : Fin n) :
    Integrable (fun x => airyCellBasis P i x * (∑ k, airyCellBasis P k x * airyCellMatrix P k j))
      (volume.restrict (Ioi t)) := by
  simp_rw [Finset.mul_sum, ← mul_assoc]
  exact integrable_finsetSum _ fun k _ => (integrable_airyCellBasis_mul P t i k).mul_const _

theorem isAdmissible_airyCellKernel {s : ℝ} {n : ℕ} (P : AiryCellPartition s n) (t : ℝ) :
    Fredholm.IsAdmissible (volume.restrict (Ioi t)) (airyCellKernel P) :=
  Fredholm.isAdmissible_finiteRankKernel _ _ (integrable_airyCellKernel_cross P t)

/-- The cell kernel with its Fredholm admissibility certificate on `(t, ∞)`. -/
@[expose] noncomputable def airyCellFredholmKernel {s : ℝ} {n : ℕ} (P : AiryCellPartition s n) (t : ℝ) :
    Fredholm.Kernel ℝ (volume.restrict (Ioi t)) :=
  ⟨airyCellKernel P, isAdmissible_airyCellKernel P t⟩

end KPZDirectedLandscape.Airy
