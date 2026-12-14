module

public import KPZDirectedLandscape.KPZFixedPoint.Recenter.WedgeCoordinates
public import KPZDirectedLandscape.Frozen.Defs.HittingAiryKernel
import Mathlib.Data.Finset.Max

/-!
The finite Brownian grid scales about the split at zero. Each predecessor
distance scales by the same factor as its site, and the product Gaussian
law transports the corresponding increments, including the zero increment.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace KPZDirectedLandscape.KPZFixedPoint

/-- Label each site by its image in the new wedge. -/
noncomputable def scalingWedgeSite (q : TASEP.Positive) (x a : ℝ) (h : FiniteWedge) :
    h.sites ≃ (rescaleWedge q x a h).sites := by
  classical
  refine Equiv.ofBijective (fun i => ⟨(i.val - x) / q.val ^ 2, ?_⟩) ⟨?_, ?_⟩
  · exact Finset.mem_image_of_mem _ i.property
  · intro i j hij
    apply Subtype.ext
    have he := congrArg Subtype.val hij
    exact sub_left_inj.mp ((div_left_inj' (pow_ne_zero _ q.property.ne')).mp he)
  · intro j
    obtain ⟨i, hi, hij⟩ := Finset.mem_image.mp j.property
    exact ⟨⟨i, hi⟩, Subtype.ext hij⟩

theorem scalingWedgeSite_val (q : TASEP.Positive) (x a : ℝ) (h : FiniteWedge)
    (i : h.sites) : (scalingWedgeSite q x a h i).val = (i.val - x) / q.val ^ 2 := rfl

theorem scalingWedgeSite_height (q : TASEP.Positive) (x a : ℝ) (h : FiniteWedge)
    (i : h.sites) :
    (rescaleWedge q x a h).height (scalingWedgeSite q x a h i) =
      (h.height i - a) / q.val := by
  simp only [rescaleWedge, scalingWedgeSite]
  congr 3
  apply Subtype.ext
  change x + q.val ^ 2 * ((i.val - x) / q.val ^ 2) = i.val
  rw [mul_div_cancel₀ _ (pow_ne_zero _ q.property.ne')]
  ring

private theorem scale_product_sign (s : ℝ) (hs : 0 < s) (i j : ℝ) :
    0 < (s * i) * (s * j) ↔ 0 < i * j := by
  rw [show (s * i) * (s * j) = (s * s) * (i * j) by ring]
  exact mul_pos_iff_of_pos_left (mul_pos hs hs)

private noncomputable def predecessorSet (J : Finset ℝ) (i : ℝ) : Finset ℝ := by
  classical
  exact insert 0 ((J.filter fun j => 0 < i * j ∧ |j| < |i|).image abs)

private theorem predecessorSet_scale (J K : Finset ℝ) (i : J) (e : J ≃ K)
    (s : ℝ) (hs : 0 < s) (he : ∀ j, (e j).val = s * j.val) :
    predecessorSet K (e i) = (predecessorSet J i).image (s * ·) := by
  classical
  have hh (j : J) : |(e j).val| = s * |j.val| := by
    rw [he, abs_mul, abs_of_pos hs]
  have hc (j : J) :
      (0 < (e i).val * (e j).val ∧ |(e j).val| < |(e i).val|) ↔
      (0 < i.val * j.val ∧ |j.val| < |i.val|) := by
    rw [hh, hh, he, he, scale_product_sign s hs, mul_lt_mul_iff_right₀ hs]
  unfold predecessorSet
  rw [Finset.image_insert, mul_zero]
  congr 1
  ext y
  simp only [Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ⟨z, ⟨hz, hp⟩, rfl⟩
    obtain ⟨j, hj⟩ := e.surjective ⟨z, hz⟩
    have hjv : (e j).val = z := congrArg Subtype.val hj
    rw [← hjv] at hp ⊢
    exact ⟨|j.val|, ⟨j.val, ⟨j.property, (hc j).mp hp⟩, rfl⟩, (hh j).symm⟩
  · rintro ⟨_, ⟨z, ⟨hz, hp⟩, rfl⟩, rfl⟩
    let j : J := ⟨z, hz⟩
    exact ⟨(e j).val, ⟨(e j).property, (hc j).mpr hp⟩, hh j⟩

private theorem scalingVariance (J K : Finset ℝ) (i : J) (e : J ≃ K)
    (s : ℝ) (hs : 0 < s) (he : ∀ j, (e j).val = s * j.val) :
    gridIncrementVariance K (e i) = Real.toNNReal s * gridIncrementVariance J i := by
  classical
  let P := predecessorSet J i
  let Q := predecessorSet K (e i)
  have hP : P.Nonempty := Finset.insert_nonempty _ _
  have hQ : Q.Nonempty := Finset.insert_nonempty _ _
  have hmax : Q.max' hQ = s * P.max' hP := by
    have hm : Q = P.image (s * ·) := predecessorSet_scale J K i e s hs he
    have hmono : Monotone (s * ·) := fun _ _ hab => mul_le_mul_of_nonneg_left hab hs.le
    rw [hmono.map_finset_max' hP]
    apply le_antisymm <;> apply Finset.max'_subset <;> rw [hm]
  change Real.toNNReal (2 * (|(e i).val| - Q.max' hQ)) =
    Real.toNNReal s * Real.toNNReal (2 * (|i.val| - P.max' hP))
  rw [he, abs_mul, abs_of_pos hs, hmax, ← Real.toNNReal_mul hs.le]
  congr 1
  ring

/-- Divide each increment by the height scale and reindex it by the scaled site. -/
noncomputable def scalingGrid (q : TASEP.Positive) (a : ℝ) (h : FiniteWedge)
    (w : h.sites → ℝ) : (rescaleWedge q 0 a h).sites → ℝ :=
  fun j => q.val⁻¹ * w ((scalingWedgeSite q 0 a h).symm j)

theorem scalingGrid_map (q : TASEP.Positive) (a : ℝ) (h : FiniteWedge) :
    MeasurePreserving (scalingGrid q a h) (gridGaussian h.sites)
      (gridGaussian (rescaleWedge q 0 a h).sites) := by
  let K := (rescaleWedge q 0 a h).sites
  let e := scalingWedgeSite q 0 a h
  let c := q.val⁻¹
  let μ (i : h.sites) := gaussianReal 0 (gridIncrementVariance h.sites i)
  let ν (j : K) := gaussianReal 0 (gridIncrementVariance K j)
  let R := MeasurableEquiv.piCongrLeft (fun _ : K => ℝ) e
  have hs : ∀ i, (e i).val = c ^ 2 * i.val := by
    intro i
    rw [scalingWedgeSite_val, sub_zero, div_eq_mul_inv, inv_pow, mul_comm]
  have hm (i : h.sites) : (μ i).map (c * ·) = ν (e i) := by
    have hv := scalingVariance h.sites K i e (c ^ 2) (sq_pos_of_pos (inv_pos.mpr q.property)) hs
    change (gaussianReal 0 _).map (c * ·) = gaussianReal 0 _
    rw [gaussianReal_map_const_mul, mul_zero, hv, Real.toNNReal_of_nonneg (sq_nonneg c)]
  have (i : h.sites) : SigmaFinite ((μ i).map (c * ·)) := by
    rw [hm]
    exact inferInstanceAs (SigmaFinite (gaussianReal 0 _))
  have hf : Measurable (fun w : h.sites → ℝ => fun i => c * w i) :=
    Measurable.of_eval fun i => (measurable_const_mul c).comp (measurable_pi_apply i)
  have hfun : scalingGrid q a h = R ∘ (fun w : h.sites → ℝ => fun i => c * w i) := by
    funext w j
    obtain ⟨i, rfl⟩ := e.surjective j
    change c * w (e.symm (e i)) = R (fun j => c * w j) (e i)
    rw [Equiv.symm_apply_apply, MeasurableEquiv.piCongrLeft_apply_apply]
  refine ⟨hfun ▸ R.measurable.comp hf, ?_⟩
  change (Measure.pi μ).map (scalingGrid q a h) = Measure.pi ν
  rw [hfun, ← Measure.map_map R.measurable hf,
    Measure.pi_map_pi (fun _ => (measurable_const_mul c).aemeasurable)]
  simp_rw [hm]
  exact Measure.pi_map_piCongrLeft e ν

theorem scalingGrid_height (q : TASEP.Positive) (a : ℝ) (h : FiniteWedge)
    (w : h.sites → ℝ) (i : h.sites) :
    gridBrownian (rescaleWedge q 0 a h).sites (scalingGrid q a h w)
        (scalingWedgeSite q 0 a h i) = gridBrownian h.sites w i / q.val := by
  classical
  let e := scalingWedgeSite q 0 a h
  let s := (q.val⁻¹) ^ 2
  have hs : 0 < s := sq_pos_of_pos (inv_pos.mpr q.property)
  have he (j : h.sites) : (e j).val = s * j.val := by
    change (scalingWedgeSite q 0 a h j).val = (q.val⁻¹) ^ 2 * j.val
    rw [scalingWedgeSite_val, sub_zero, div_eq_mul_inv, inv_pow, mul_comm]
  have hh (j : h.sites) : |(e j).val| = s * |j.val| := by
    rw [he, abs_mul, abs_of_pos hs]
  simp only [gridBrownian, div_eq_inv_mul, Finset.mul_sum]
  symm
  apply Fintype.sum_equiv e
  intro j
  change q.val⁻¹ * (if _ then w j else 0) =
    if 0 < (e i).val * (e j).val ∧ |(e j).val| ≤ |(e i).val|
      then scalingGrid q a h w (e j) else 0
  have hc : (0 < (e i).val * (e j).val ∧ |(e j).val| ≤ |(e i).val|) ↔
      (0 < i.val * j.val ∧ |j.val| ≤ |i.val|) := by
    rw [hh, hh, he, he, scale_product_sign s hs, mul_le_mul_iff_right₀ hs]
  simp only [hc, scalingGrid, e, Equiv.symm_apply_apply, mul_ite, mul_zero]

end KPZDirectedLandscape.KPZFixedPoint
