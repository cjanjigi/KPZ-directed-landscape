module

public import KPZDirectedLandscape.KPZFixedPoint.AiryHit.GaussianHit
public import KPZDirectedLandscape.KPZFixedPoint.GaussianMax.Maximum
import Mathlib.Data.Finset.Sort

/-! Gaussian maximum moments on each truncated half of the frozen grid. -/

public section

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators Classical ENNReal NNReal

namespace KPZDirectedLandscape.KPZFixedPoint

private theorem upperKernel_distance_injective (left : Bool) :
    Function.Injective (sideDistance left) := by
  cases left <;> simp [sideDistance, Function.Injective]

theorem upperKernel_distance_eq_abs (left : Bool) (x : ℝ)
    (hx : 0 ≤ sideDistance left x) : sideDistance left x = |x| := by
  cases left
  · exact (abs_of_nonneg hx).symm
  · exact (abs_of_nonpos (neg_nonneg.mp hx)).symm

private theorem upperKernel_positive_mul (left : Bool) {x y : ℝ}
    (hx : 0 < sideDistance left x) :
    0 < x * y ↔ 0 < sideDistance left y := by
  cases left
  · exact (mul_pos_iff_of_pos_left hx)
  · change 0 < -x at hx
    change 0 < x * y ↔ 0 < -y
    calc
      0 < x * y ↔ 0 < (-x) * (-y) := by rw [neg_mul_neg]
      _ ↔ 0 < -y := mul_pos_iff_of_pos_left hx

private theorem upperKernel_projection {ι : Type*} [Fintype ι]
    (μ : ι → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)] (p : ι → Prop) [DecidablePred p] :
    MeasurePreserving (fun w : ι → ℝ => fun i : Subtype p => w i)
      (Measure.pi μ) (Measure.pi fun i : Subtype p => μ i) :=
  measurePreserving_fst.comp (measurePreserving_piEquivPiSubtypeProd μ p)

private noncomputable def upperKernel_sortedEquiv {S : Type*} [Fintype S]
    (D : S → ℝ) (hD : Function.Injective D) :
    {e : Fin (Fintype.card S) ≃ S // ∀ i j, D (e i) ≤ D (e j) ↔ i ≤ j} := by
  letI : LinearOrder S := LinearOrder.lift' D hD
  let e := Fintype.orderIsoFinOfCardEq S rfl
  exact ⟨e.toEquiv, fun _ _ => e.le_iff_le⟩

/-- A measurable maximum majorizing the absolute sampled heights up to time `T`. -/
theorem exists_upperKernel_grid_max (J : Finset ℝ) (left : Bool) (T : ℝ) (hT : 0 ≤ T) :
    ∃ M : (J → ℝ) → ℝ, Measurable M ∧ (∀ w, 0 ≤ M w) ∧
      (∀ w (i : J), 0 ≤ sideDistance left i → sideDistance left i ≤ T →
        |gridBrownian J w i| ≤ M w) ∧
      ∀ a : ℝ, 0 ≤ a →
        Integrable (fun w => Real.exp (a * M w)) (gridGaussian J) ∧
        (∫ w, Real.exp (a * M w) ∂gridGaussian J) ≤ 1 + 2 * Real.exp (4 * a ^ 2 * T) := by
  let d (x : J) := sideDistance left x
  let p (x : J) := 0 < d x ∧ d x ≤ T
  let S := Subtype p
  let D (x : S) := d x.val
  let n := Fintype.card S
  let q := upperKernel_sortedEquiv D
    (fun x y h => Subtype.ext (Subtype.ext (upperKernel_distance_injective left h)))
  let e : Fin n ≃ S := q.val
  have heLe (i j : Fin n) : D (e i) ≤ D (e j) ↔ i ≤ j := q.property i j
  have heLt (i j : Fin n) : D (e i) < D (e j) ↔ i < j := by
    rw [lt_iff_not_ge, heLe, lt_iff_not_ge]
  let t : Fin (n + 1) → ℝ := Fin.cases 0 (fun j => D (e j))
  have td (j : Fin n) : t j.succ = D (e j) := rfl
  have ht0 : t 0 = 0 := rfl
  have ht : Monotone t := by
    intro i j hij
    induction i using Fin.cases with
    | zero =>
      induction j using Fin.cases with
      | zero => rfl
      | succ j => exact (e j).property.1.le
    | succ i =>
      induction j using Fin.cases with
      | zero =>
        change i.val + 1 ≤ 0 at hij
        omega
      | succ j =>
        change D (e i) ≤ D (e j)
        change i.val + 1 ≤ j.val + 1 at hij
        exact (heLe i j).mpr (show i.val ≤ j.val by omega)
  have htT (j : Fin (n + 1)) : t j ≤ T := by
    induction j using Fin.cases with
    | zero => exact hT
    | succ j => exact (e j).property.2
  have previous (k : Fin n) :
      (insert (0 : ℝ) ((J.filter fun y => 0 < ((e k).val : ℝ) * y ∧
        |y| < |((e k).val : ℝ)|).image abs)).max' (Finset.insert_nonempty _ _) =
      t k.castSucc := by
    have hk : 0 < d (e k).val := (e k).property.1
    have hak : |((e k).val : ℝ)| = D (e k) :=
      (upperKernel_distance_eq_abs left _ hk.le).symm
    have prev_le : ∀ j : Fin n, j < k → D (e j) ≤ t k.castSucc := by
      intro j hj
      exact ht (show j.succ ≤ k.castSucc from hj)
    apply le_antisymm
    · apply Finset.max'_le
      intro b hb
      rcases Finset.mem_insert.mp hb with rfl | hb
      · exact ht (Fin.zero_le _)
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hb
      obtain ⟨hyJ, hySign, hylt⟩ := Finset.mem_filter.mp hy
      have hypos := (upperKernel_positive_mul left hk).mp hySign
      have hay := upperKernel_distance_eq_abs left y hypos.le
      let x : S := ⟨⟨y, hyJ⟩, hypos, by
        change sideDistance left y ≤ T
        rw [hay]
        exact hylt.le.trans (hak ▸ (e k).property.2)⟩
      have he : e.symm x < k := by
        apply (heLt _ _).mp
        rw [e.apply_symm_apply]
        change sideDistance left y < D (e k)
        rwa [hay, ← hak]
      simpa only [Equiv.apply_symm_apply, D, d, x, hay] using prev_le (e.symm x) he
    · apply Finset.le_max'
      by_cases hk0 : k.val = 0
      · have hk' : k.castSucc = 0 := Fin.ext hk0
        rw [hk', ht0]
        exact Finset.mem_insert_self _ _
      · let j : Fin n := ⟨k.val - 1, by omega⟩
        have hjk : j < k := by change k.val - 1 < k.val; omega
        have hj : j.succ = k.castSucc := Fin.ext (by change k.val - 1 + 1 = k.val; omega)
        rw [← hj, td]
        apply Finset.mem_insert_of_mem
        apply Finset.mem_image.mpr
        refine ⟨(e j).val.val, Finset.mem_filter.mpr ⟨(e j).val.property, ?_, ?_⟩, ?_⟩
        · exact (upperKernel_positive_mul left hk).mpr (e j).property.1
        · rw [← upperKernel_distance_eq_abs left _ (e j).property.1.le, hak]
          exact (heLt j k).mpr hjk
        · exact (upperKernel_distance_eq_abs left _ (e j).property.1.le).symm
  let W (w : J → ℝ) (k : Fin n) := w (e k).val
  have hW : MeasurePreserving W (gridGaussian J) (gaussianIncrementMeasure t) := by
    let μ (x : J) := gaussianReal 0 (gridIncrementVariance J x)
    have hproj := upperKernel_projection μ p
    have hμ : (fun k : Fin n => μ (e k).val) =
        fun k => gaussianReal 0 (Real.toNNReal (2 * (t k.succ - t k.castSucc))) := by
      funext k
      simp only [μ, gridIncrementVariance, previous, td]
      rw [← upperKernel_distance_eq_abs left _ (e k).property.1.le]
    rw [show gaussianIncrementMeasure t = Measure.pi (fun k : Fin n => μ (e k).val) by
      rw [hμ]; rfl]
    have hperm := (measurePreserving_piCongrLeft (α := fun _ : Fin n => ℝ)
      (fun k : Fin n => μ (e k).val) e.symm)
    have heq : (fun x : S => μ (e (e.symm x)).val) = fun x : S => μ x.val := by
      simp only [Equiv.apply_symm_apply]
    change MeasurePreserving _ (Measure.pi (fun x : S => μ (e (e.symm x)).val)) _ at hperm
    rw [heq] at hperm
    have hw : (MeasurableEquiv.piCongrLeft (fun _ : Fin n => ℝ) e.symm) ∘
        (fun w : J → ℝ => fun i : S => w i.val) = W := by
      funext w k
      simp only [Function.comp_apply, MeasurableEquiv.coe_piCongrLeft,
        Equiv.piCongrLeft_apply_eq_cast, Equiv.symm_symm, cast_eq, W]
    rw [← hw]
    exact hperm.comp hproj
  let M (w : J → ℝ) := gridAbsMaximum (W w)
  have hm : Measurable M := continuous_gridAbsMaximum.measurable.comp hW.measurable
  refine ⟨M, hm, fun w => gridAbsMaximum_nonneg _, ?_, ?_⟩
  · intro w x hx hxT
    rcases hx.eq_or_lt with hz | hp
    · have hx0 : x.val = 0 := upperKernel_distance_injective left
        (hz.symm.trans (by cases left <;> simp [sideDistance]))
      rw [mqrGridBrownian_zero J w x hx0, abs_zero]
      exact gridAbsMaximum_nonneg _
    · let k := e.symm ⟨x, hp, hxT⟩
      have hk : (e k).val = x := congrArg Subtype.val (e.apply_symm_apply ⟨x, hp, hxT⟩)
      have hsum : gridBrownian J w x = gridPartialSum (W w) k.succ := by
        rw [gridBrownian, gridPartialSum]
        symm
        refine (Fintype.sum_equiv e _ (fun y =>
          if (e.symm y).val < k.succ.val then w y.val else 0) ?_).trans ?_
        · intro j
          change (if j.val < k.succ.val then w (e j).val else 0) = _
          rw [show e.symm (e j) = j from e.symm_apply_apply j]
        · -- Split the frozen sum into included and excluded coordinates.
          rw [← Fintype.sum_subtype_add_sum_subtype p]
          have hz : (∑ y : Subtype (fun y => ¬ p y),
              if 0 < (x : ℝ) * y.val ∧ |(y.val : ℝ)| ≤ |(x : ℝ)| then w y.val else 0) = 0 := by
            apply Finset.sum_eq_zero
            intro y _
            apply ite_eq_right
            rintro ⟨hs, hl⟩
            have hs' := (upperKernel_positive_mul left hp).mp hs
            rw [← upperKernel_distance_eq_abs left _ hs'.le,
              ← upperKernel_distance_eq_abs left _ hx] at hl
            exact y.property ⟨hs', hl.trans hxT⟩
          rw [hz, add_zero]
          apply Finset.sum_congr rfl
          intro y _
          have hy : 0 < sideDistance left y.val := y.property.1
          have he : (e.symm y).val < k.succ.val ↔
              0 < (x : ℝ) * y.val ∧ |(y.val : ℝ)| ≤ |(x : ℝ)| := by
            rw [(upperKernel_positive_mul left hp), and_iff_right hy,
              ← upperKernel_distance_eq_abs left _ hy.le,
              ← upperKernel_distance_eq_abs left _ hx, ← hk]
            have hyk : e.symm y ≤ k ↔ D y ≤ D (e k) := by
              simpa only [Equiv.apply_symm_apply] using
                (heLe (e.symm y) k).symm
            exact Nat.lt_succ_iff.trans hyk
          simp only [he]
      rw [hsum]
      exact le_gridAbsMaximum_iff.mpr ⟨k.succ, le_rfl⟩
  · intro a ha
    obtain ⟨hi, hb⟩ := integral_exp_gridAbsMaximum_le t ht a ha
    refine ⟨hW.integrable_comp_of_integrable hi, ?_⟩
    have hmap : AEStronglyMeasurable (fun v => Real.exp (a * gridAbsMaximum v))
        (Measure.map W (gridGaussian J)) := hW.map_eq.symm ▸ hi.aestronglyMeasurable
    change (∫ w, Real.exp (a * gridAbsMaximum (W w)) ∂gridGaussian J) ≤ _
    rw [← integral_map hW.measurable.aemeasurable hmap, hW.map_eq]
    exact hb.trans (by
      rw [ht0, sub_zero]
      gcongr
      exact htT _)

end KPZDirectedLandscape.KPZFixedPoint
