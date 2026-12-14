module

public import KPZDirectedLandscape.KPZFixedPoint.SiteContinuity.IndexedWedge
public import KPZDirectedLandscape.Frozen.Defs.GridGaussian
public import KPZDirectedLandscape.Frozen.Defs.GridBrownian
import Mathlib.Topology.Order.Lattice

/-! A fixed standard normal product for the increments of all strictly negative grids. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace KPZDirectedLandscape.KPZFixedPoint

noncomputable def siteStandardGaussian (n : ℕ) : Measure (Fin (n + 1) → ℝ) :=
  Measure.pi fun _ => gaussianReal 0 1

instance siteStandardGaussian_probability (n : ℕ) :
    IsProbabilityMeasure (siteStandardGaussian n) := by
  unfold siteStandardGaussian
  infer_instance

/-- Twice the gap from the preceding point, with the origin included. -/
noncomputable def siteGridVariance {n : ℕ} (x : Fin (n + 1) → ℝ) (i : Fin (n + 1)) :
    ℝ≥0 := Real.toNNReal (2 * (-x i -
      Finset.univ.sup' Finset.univ_nonempty (fun j => if i < j then -x j else 0)))

private theorem siteGrid_tests {n : ℕ} {x : Fin (n + 1) → ℝ}
    (hx : StrictMono x) (hneg : ∀ i, x i < 0) (i j : Fin (n + 1)) :
    (0 < x i * x j ∧ |x j| < |x i| ↔ i < j) ∧
    (0 < x i * x j ∧ |x j| ≤ |x i| ↔ i ≤ j) := by
  simp only [mul_pos_of_neg_of_neg (hneg i) (hneg j), true_and,
    abs_of_neg (hneg i), abs_of_neg (hneg j), neg_lt_neg_iff, neg_le_neg_iff,
    hx.lt_iff_lt, hx.le_iff_le, and_self]

private theorem siteGridVariance_eq {n : ℕ} {x a : Fin (n + 1) → ℝ}
    (hx : StrictMono x) (hneg : ∀ i, x i < 0) (i : Fin (n + 1)) :
    gridIncrementVariance (indexedWedge x a).sites (indexedWedgeEquiv hx.injective i) =
      siteGridVariance x i := by
  classical
  let J := (indexedWedge x a).sites
  let S := insert (0 : ℝ) ((J.filter fun y => 0 < x i * y ∧ |y| < |x i|).image abs)
  let f (j : Fin (n + 1)) := if i < j then -x j else 0
  have hS : S = Finset.univ.image f := by
    ext y
    simp only [S, J, indexedWedge, Finset.mem_insert, Finset.mem_image, Finset.mem_filter,
      Finset.mem_univ, true_and]
    constructor
    · rintro (rfl | ⟨_, ⟨⟨j, rfl⟩, hj⟩, rfl⟩)
      · exact ⟨i, by simp [f]⟩
      · exact ⟨j, by simp only [f, ite_eq_left ((siteGrid_tests hx hneg i j).1.mp hj),
          abs_of_neg (hneg j)]⟩
    · rintro ⟨j, rfl⟩
      by_cases hj : i < j
      · exact Or.inr ⟨x j, ⟨⟨j, rfl⟩, (siteGrid_tests hx hneg i j).1.mpr hj⟩,
          by simp only [f, ite_eq_left hj, abs_of_neg (hneg j)]⟩
      · exact Or.inl (ite_eq_right hj)
  have heq : S.max' (Finset.insert_nonempty _ _) =
      Finset.univ.sup' Finset.univ_nonempty f := by
    apply le_antisymm
    · apply Finset.max'_le
      intro y hy
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp (hS ▸ hy)
      exact Finset.le_sup' f hj
    · apply Finset.sup'_le
      intro j hj
      exact Finset.le_max' S _ (hS.symm ▸ Finset.mem_image_of_mem f hj)
  simp only [gridIncrementVariance, siteGridVariance, indexedWedgeEquiv_val]
  change Real.toNNReal (2 * (|x i| - S.max' _)) = Real.toNNReal (2 * (-x i - _))
  rw [heq, abs_of_neg (hneg i)]

/-- The Brownian displacement in fixed Gaussian coordinates. -/
noncomputable def siteGridDisplacement {n : ℕ} (x w : Fin (n + 1) → ℝ) (i : Fin (n + 1)) :
    ℝ := ∑ j, if i ≤ j then Real.sqrt (siteGridVariance x j) * w j else 0

/-- Rescale the normal coordinates and give them the site-subtype indexing. -/
noncomputable def siteGridSample {n : ℕ} {x a : Fin (n + 1) → ℝ}
    (hx : Function.Injective x) (w : Fin (n + 1) → ℝ) : (indexedWedge x a).sites → ℝ :=
  MeasurableEquiv.piCongrLeft (fun _ => ℝ) (indexedWedgeEquiv hx)
    (fun j => Real.sqrt (siteGridVariance x j) * w j)

theorem siteGridSample_measurePreserving {n : ℕ} {x a : Fin (n + 1) → ℝ}
    (hx : StrictMono x) (hneg : ∀ i, x i < 0) :
    MeasurePreserving (siteGridSample (a := a) hx.injective)
      (siteStandardGaussian n) (gridGaussian (indexedWedge x a).sites) := by
  let μ (i : Fin (n + 1)) :=
    gaussianReal 0 (gridIncrementVariance (indexedWedge x a).sites
      (indexedWedgeEquiv hx.injective i))
  have hs (i : Fin (n + 1)) :
      MeasurePreserving (fun w : ℝ => Real.sqrt (siteGridVariance x i) * w)
        (gaussianReal 0 1) (μ i) := by
    refine ⟨by fun_prop, ?_⟩
    rw [gaussianReal_map_const_mul, mul_zero, mul_one]
    dsimp only [μ]
    rw [siteGridVariance_eq hx hneg]
    congr 1
    apply NNReal.eq
    exact Real.sq_sqrt (NNReal.coe_nonneg _)
  exact (measurePreserving_piCongrLeft
    (fun i => gaussianReal 0 (gridIncrementVariance (indexedWedge x a).sites i))
    (indexedWedgeEquiv hx.injective)).comp (measurePreserving_pi _ _ hs)

theorem siteGridDisplacement_eq {n : ℕ} {x a : Fin (n + 1) → ℝ}
    (hx : StrictMono x) (hneg : ∀ i, x i < 0) (w : Fin (n + 1) → ℝ) (i : Fin (n + 1)) :
    gridBrownian (indexedWedge x a).sites (siteGridSample hx.injective w)
      (indexedWedgeEquiv hx.injective i) = siteGridDisplacement x w i := by
  classical
  rw [gridBrownian, siteGridDisplacement,
    ← (indexedWedgeEquiv (a := a) hx.injective).sum_comp]
  apply Finset.sum_congr rfl
  intro j _
  simp only [indexedWedgeEquiv_val, (siteGrid_tests hx hneg i j).2, siteGridSample,
    MeasurableEquiv.piCongrLeft_apply_apply]

theorem siteGridDisplacement_continuous {n : ℕ}
    (w : Fin (n + 1) → ℝ) (i : Fin (n + 1)) :
    Continuous (fun x : Fin (n + 1) → ℝ => siteGridDisplacement x w i) := by
  have hv (j : Fin (n + 1)) :
      Continuous (fun x : Fin (n + 1) → ℝ => (siteGridVariance x j : ℝ)) := by
    simp only [siteGridVariance, Real.coe_toNNReal']
    refine ((continuous_const.mul
      ((continuous_apply j).neg.sub (Continuous.finset_sup'_apply Finset.univ_nonempty
        (fun k _ => ?_)))).max continuous_const)
    split_ifs
    · exact (continuous_apply k).neg
    · exact continuous_const
  unfold siteGridDisplacement
  apply continuous_finsetSum
  intro j _
  split_ifs
  · exact (Real.continuous_sqrt.comp (hv j)).mul continuous_const
  · exact continuous_const

theorem siteGridDisplacement_measurable {n : ℕ}
    (x : Fin (n + 1) → ℝ) (i : Fin (n + 1)) :
    Measurable (fun w : Fin (n + 1) → ℝ => siteGridDisplacement x w i) := by
  unfold siteGridDisplacement
  refine Finset.measurable_sum _ fun j _ => ?_
  split_ifs
  · exact measurable_const.mul (measurable_pi_apply j)
  · exact measurable_const

end KPZDirectedLandscape.KPZFixedPoint
