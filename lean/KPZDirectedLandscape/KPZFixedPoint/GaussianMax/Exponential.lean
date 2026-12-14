module

public import KPZDirectedLandscape.KPZFixedPoint.GaussianMax.GaussianGrid
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.Martingale.Basic

/-! Signed exponential martingales and their finite first-crossing estimate. -/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace KPZDirectedLandscape.KPZFixedPoint

private abbrev GridPast (n k : ℕ) := {i : Fin n // i.val < k} → ℝ
private abbrev GridFuture (n k : ℕ) := {i : Fin n // ¬ i.val < k} → ℝ

private def gridPrefix {n : ℕ} (k : ℕ) (w : Fin n → ℝ) : GridPast n k :=
  fun i => w i

private theorem gridPrefix_measurable {n : ℕ} (k : ℕ) :
    Measurable (gridPrefix (n := n) k) :=
  measurable_pi_iff.mpr fun _ => measurable_pi_apply _

private def gaussianGridFiltration (n : ℕ) : Filtration ℕ (inferInstance : MeasurableSpace (Fin n → ℝ)) where
  seq k := MeasurableSpace.comap (gridPrefix (n := n) k) inferInstance
  mono' := by
    intro i j hij s hs
    obtain ⟨t, ht, rfl⟩ := MeasurableSpace.measurableSet_comap.mp hs
    let r : GridPast n j → GridPast n i := fun w k => w ⟨k, k.property.trans_le hij⟩
    have hr : Measurable r := measurable_pi_iff.mpr fun _ => measurable_pi_apply _
    exact MeasurableSpace.measurableSet_comap.mpr ⟨r ⁻¹' t, ht.preimage hr, rfl⟩
  le' k := (gridPrefix_measurable k).comap_le

private noncomputable def gaussianGridLaw {n : ℕ} (t : Fin (n + 1) → ℝ) (i : Fin n) :
    Measure ℝ :=
  gaussianReal 0 (Real.toNNReal (2 * (t i.succ - t i.castSucc)))

private instance gaussianGridLaw_probability {n : ℕ} (t : Fin (n + 1) → ℝ) (i : Fin n) :
    IsProbabilityMeasure (gaussianGridLaw t i) := by
  unfold gaussianGridLaw
  infer_instance

private noncomputable def gaussianGridWeight {n : ℕ} (t : Fin (n + 1) → ℝ) (b : ℝ)
    (i : Fin n) (x : ℝ) : ℝ :=
  Real.exp (b * x - b ^ 2 * (t i.succ - t i.castSucc))

private theorem gaussianGridWeight_integrable {n : ℕ} (t : Fin (n + 1) → ℝ) (b : ℝ) (i : Fin n) :
    Integrable (gaussianGridWeight t b i) (gaussianGridLaw t i) := by
  change Integrable (fun x => Real.exp (b * x - b ^ 2 * (t i.succ - t i.castSucc))) _
  simp only [Real.exp_sub, div_eq_mul_inv]
  exact (integrable_exp_mul_gaussianReal b).mul_const _

private theorem gaussianGridWeight_integral {n : ℕ} {t : Fin (n + 1) → ℝ} (ht : Monotone t)
    (b : ℝ) (i : Fin n) : (∫ x, gaussianGridWeight t b i x ∂gaussianGridLaw t i) = 1 := by
  have hd := sub_nonneg.mpr (ht i.castSucc_le_succ)
  simp only [gaussianGridWeight, Real.exp_sub, integral_div]
  change mgf (fun x : ℝ => x) (gaussianGridLaw t i) b / _ = 1
  rw [gaussianGridLaw, congrFun mgf_fun_id_gaussianReal b, Real.coe_toNNReal _ (by positivity)]
  have he : 0 * b + 2 * (t i.succ - t i.castSucc) * b ^ 2 / 2 =
      b ^ 2 * (t i.succ - t i.castSucc) := by ring
  rw [he, div_self (Real.exp_ne_zero _)]

private noncomputable def gaussianGridExponential {n : ℕ} (t : Fin (n + 1) → ℝ)
    (b : ℝ) (k : ℕ) (w : Fin n → ℝ) : ℝ :=
  ∏ i : Fin n, if i.val < k then gaussianGridWeight t b i (w i) else 1

private theorem gaussianGridExponential_prefix {n : ℕ} (t : Fin (n + 1) → ℝ) (b : ℝ)
    (k : ℕ) (w : Fin n → ℝ) :
    gaussianGridExponential t b k w =
      ∏ i : {i : Fin n // i.val < k}, gaussianGridWeight t b i (gridPrefix k w i) := by
  classical
  rw [gaussianGridExponential, ← Finset.prod_filter, ← Finset.prod_subtype_eq_prod_filter,
    Finset.subtype_univ]
  rfl

private noncomputable def gaussianGridFactor {n : ℕ} (t : Fin (n + 1) → ℝ) (b : ℝ)
    (k : ℕ) (i : Fin n) (x : ℝ) : ℝ :=
  if i.val < k then gaussianGridWeight t b i x else 1

private theorem gaussianGridFactor_integral {n : ℕ} {t : Fin (n + 1) → ℝ} (ht : Monotone t)
    (b : ℝ) (k : ℕ) (i : Fin n) :
    (∫ x, gaussianGridFactor t b k i x ∂gaussianGridLaw t i) = 1 := by
  unfold gaussianGridFactor
  split_ifs
  · exact gaussianGridWeight_integral ht b i
  · simp

private theorem gaussianGridExponential_integrable {n : ℕ} (t : Fin (n + 1) → ℝ) (b : ℝ) (k : ℕ) :
    Integrable (gaussianGridExponential t b k) (gaussianIncrementMeasure t) := by
  change Integrable (fun w : Fin n → ℝ => ∏ i, gaussianGridFactor t b k i (w i))
    (Measure.pi (gaussianGridLaw t))
  apply Integrable.fintype_prod
  intro i
  change Integrable (fun x => gaussianGridFactor t b k i x) (gaussianGridLaw t i)
  unfold gaussianGridFactor
  split_ifs
  · exact gaussianGridWeight_integrable t b i
  · exact integrable_const _

private theorem gaussianGridExponential_integral {n : ℕ} {t : Fin (n + 1) → ℝ} (ht : Monotone t)
    (b : ℝ) (k : ℕ) : (∫ w, gaussianGridExponential t b k w ∂gaussianIncrementMeasure t) = 1 := by
  change (∫ w : Fin n → ℝ, ∏ i, gaussianGridFactor t b k i (w i)
    ∂Measure.pi (gaussianGridLaw t)) = 1
  rw [integral_fintype_prod_eq_prod]
  simp only [gaussianGridFactor_integral ht, Finset.prod_const_one]

private theorem gaussianGridExponential_setIntegral {n : ℕ} {t : Fin (n + 1) → ℝ} (ht : Monotone t)
    (b : ℝ) {j k : ℕ} (hjk : j ≤ k) {s : Set (Fin n → ℝ)}
    (hs : MeasurableSet[gaussianGridFiltration n j] s) :
    (∫ w in s, gaussianGridExponential t b j w ∂gaussianIncrementMeasure t) =
      ∫ w in s, gaussianGridExponential t b k w ∂gaussianIncrementMeasure t := by
  obtain ⟨A, hA, rfl⟩ := MeasurableSpace.measurableSet_comap.mp hs
  let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin n => ℝ) (fun i => i.val < j)
  let μ := Measure.pi (fun i : {i : Fin n // i.val < j} => gaussianGridLaw t i)
  let ν := Measure.pi (fun i : {i : Fin n // ¬ i.val < j} => gaussianGridLaw t i)
  have he : MeasurePreserving e (gaussianIncrementMeasure t) (μ.prod ν) :=
    measurePreserving_piEquivPiSubtypeProd _ _
  let P (v : GridPast n j) := ∏ i : {i : Fin n // i.val < j}, gaussianGridWeight t b i (v i)
  let Q (v : GridFuture n j) :=
    ∏ i : {i : Fin n // ¬ i.val < j}, gaussianGridFactor t b k i (v i)
  let : IsProbabilityMeasure μ := by
    dsimp [μ]
    infer_instance
  let : IsProbabilityMeasure ν := by
    dsimp [ν]
    infer_instance
  have hP (w : Fin n → ℝ) : gaussianGridExponential t b j w = P (e w).1 :=
    gaussianGridExponential_prefix t b j w
  have hPQ (w : Fin n → ℝ) : gaussianGridExponential t b k w = P (e w).1 * Q (e w).2 := by
    rw [gaussianGridExponential, ← Fintype.prod_subtype_mul_prod_subtype (fun i : Fin n => i.val < j)]
    congr 1
    apply Finset.prod_congr rfl
    intro i _
    exact ite_eq_left (i.property.trans_le hjk)
  have hQ : (∫ v, Q v ∂ν) = 1 := by
    change (∫ v : GridFuture n j, ∏ i : {i : Fin n // ¬ i.val < j},
      gaussianGridFactor t b k i (v i) ∂ν) = 1
    rw [integral_fintype_prod_eq_prod (fun i : {i : Fin n // ¬ i.val < j} =>
      gaussianGridFactor t b k i)]
    simp only [gaussianGridFactor_integral ht, Finset.prod_const_one]
  have transfer (f : (Fin n → ℝ) → ℝ) (g : GridFuture n j → ℝ)
      (hf : ∀ w, f w = P (e w).1 * g (e w).2) :
      (∫ w in gridPrefix j ⁻¹' A, f w ∂gaussianIncrementMeasure t) =
        (∫ v in A, P v ∂μ) * ∫ v, g v ∂ν := by
    rw [← integral_indicator (hA.preimage (gridPrefix_measurable j)), ← integral_indicator hA,
      ← integral_prod_mul, ← he.integral_comp']
    apply integral_congr_ae
    filter_upwards with w
    change (gridPrefix j ⁻¹' A).indicator f w = A.indicator P (e w).1 * g (e w).2
    by_cases hw : gridPrefix j w ∈ A
    · rw [indicator_of_mem (show w ∈ gridPrefix j ⁻¹' A from hw),
        indicator_of_mem (show (e w).1 ∈ A from hw), hf]
    · rw [indicator_of_notMem (show w ∉ gridPrefix j ⁻¹' A from hw),
        indicator_of_notMem (show (e w).1 ∉ A from hw), zero_mul]
  rw [transfer _ Q hPQ, transfer _ (fun _ => 1) (fun w => by rw [mul_one, hP]), hQ,
    integral_const, probReal_univ, smul_eq_mul, one_mul]

private theorem gaussianGridExponential_martingale {n : ℕ} {t : Fin (n + 1) → ℝ} (ht : Monotone t)
    (b : ℝ) : Martingale (gaussianGridExponential t b) (gaussianGridFiltration n)
      (gaussianIncrementMeasure t) := by
  refine martingale_of_setIntegral_eq_succ ?_ (gaussianGridExponential_integrable t b)
    (fun j _ hs => gaussianGridExponential_setIntegral ht b j.le_succ hs)
  intro k
  have hp : @Measurable _ _ (gaussianGridFiltration n k) _ (gridPrefix (n := n) k) :=
    comap_measurable _
  change StronglyMeasurable[gaussianGridFiltration n k] (fun w => gaussianGridExponential t b k w)
  simp_rw [gaussianGridExponential_prefix]
  apply Measurable.stronglyMeasurable
  apply Finset.measurable_prod
  intro i _
  exact (((measurable_const.mul (measurable_pi_apply i)).sub measurable_const).exp).comp hp

private theorem gaussianGridExponential_nonneg {n : ℕ} (t : Fin (n + 1) → ℝ) (b : ℝ)
    (k : ℕ) (w : Fin n → ℝ) : 0 ≤ gaussianGridExponential t b k w := by
  apply Finset.prod_nonneg
  intro i _
  split_ifs
  · exact Real.exp_nonneg _
  · exact zero_le_one

private theorem gaussianGridExponential_lower {n : ℕ} {t : Fin (n + 1) → ℝ} (ht : Monotone t)
    (b : ℝ) (w : Fin n → ℝ) (k : Fin (n + 1)) :
    Real.exp (b * gridPartialSum w k - b ^ 2 * (t (Fin.last n) - t 0)) ≤
      gaussianGridExponential t b k w := by
  have h (i : Fin n) :
      Real.exp (b * (if i.val < k.val then w i else 0) - b ^ 2 * (t i.succ - t i.castSucc)) ≤
        if i.val < k.val then gaussianGridWeight t b i (w i) else 1 := by
    split_ifs
    · exact le_rfl
    · rw [← Real.exp_zero, Real.exp_le_exp, mul_zero, zero_sub, neg_nonpos]
      exact mul_nonneg (sq_nonneg _) (sub_nonneg.mpr (ht i.castSucc_le_succ))
  unfold gridPartialSum gaussianGridExponential
  rw [← gaussianGrid_time_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
    Real.exp_sum]
  exact Finset.prod_le_prod₀ (fun _ _ => Real.exp_nonneg _) (fun i _ => h i)

private theorem gaussianGrid_sum_measurable {n : ℕ} (k : Fin (n + 1)) :
    @Measurable _ _ (gaussianGridFiltration n k.val) _ (fun w => gridPartialSum w k) := by
  classical
  have hp : @Measurable _ _ (gaussianGridFiltration n k.val) _ (gridPrefix (n := n) k.val) :=
    comap_measurable _
  have he (w : Fin n → ℝ) : gridPartialSum w k =
      ∑ i : {i : Fin n // i.val < k.val}, gridPrefix k.val w i := by
    rw [gridPartialSum, ← Finset.sum_filter, ← Finset.sum_subtype_eq_sum_filter, Finset.subtype_univ]
    rfl
  simp_rw [he]
  exact (Finset.measurable_sum _ fun i _ => measurable_pi_apply i).comp hp

/-- At the first crossing of either sign, the sum of the two exponential martingales
dominates the crossing threshold. Its terminal expectation is two. -/
theorem gaussianGrid_first_crossing {n : ℕ} {t : Fin (n + 1) → ℝ} (ht : Monotone t)
    (a u : ℝ) (ha : 0 ≤ a) :
    Real.exp (a * u - a ^ 2 * (t (Fin.last n) - t 0)) *
      (gaussianIncrementMeasure t).real {w | u ≤ gridAbsMaximum w} ≤ 2 := by
  classical
  let A (k : Fin (n + 1)) := {w : Fin n → ℝ | u ≤ |gridPartialSum w k|}
  let B (k : Fin (n + 1)) :=
    A k \ ⋃ l : {l : Fin (n + 1) // l < k}, A l
  let c := Real.exp (a * u - a ^ 2 * (t (Fin.last n) - t 0))
  let Z (k : ℕ) (w : Fin n → ℝ) := gaussianGridExponential t a k w + gaussianGridExponential t (-a) k w
  have hmart : Martingale Z (gaussianGridFiltration n) (gaussianIncrementMeasure t) :=
    (gaussianGridExponential_martingale ht a).add (gaussianGridExponential_martingale ht (-a))
  have hA (k : Fin (n + 1)) : MeasurableSet[gaussianGridFiltration n k.val] (A k) :=
    measurableSet_le measurable_const (continuous_abs.measurable.comp (gaussianGrid_sum_measurable k))
  have hB (k : Fin (n + 1)) : MeasurableSet[gaussianGridFiltration n k.val] (B k) :=
    (hA k).diff (MeasurableSet.iUnion fun l => (gaussianGridFiltration n).mono l.property.le _ (hA l))
  have hBm (k : Fin (n + 1)) : MeasurableSet (B k) := (gaussianGridFiltration n).le k _ (hB k)
  have hd : Pairwise (fun k l => Disjoint (B k) (B l)) := by
    intro k l hkl
    rw [Set.disjoint_left]
    intro w hk hl
    rcases lt_or_gt_of_ne hkl with h | h
    · exact hl.2 (mem_iUnion.mpr ⟨⟨k, h⟩, hk.1⟩)
    · exact hk.2 (mem_iUnion.mpr ⟨⟨l, h⟩, hl.1⟩)
  have he : {w | u ≤ gridAbsMaximum w} = ⋃ k, B k := by
    ext w
    change (u ≤ gridAbsMaximum w) ↔ _
    rw [le_gridAbsMaximum_iff]
    constructor
    · intro hw
      let J := Finset.univ.filter fun k => w ∈ A k
      obtain ⟨k, hk⟩ := hw
      have hJ : J.Nonempty := ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩⟩
      refine mem_iUnion.mpr ⟨J.min' hJ, (Finset.mem_filter.mp (J.min'_mem hJ)).2, ?_⟩
      intro hprev
      obtain ⟨l, hl⟩ := mem_iUnion.mp hprev
      exact l.property.not_ge (J.min'_le l (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hl⟩))
    · intro hw
      obtain ⟨k, hk⟩ := mem_iUnion.mp hw
      exact ⟨k, hk.1⟩
  have hz (k : ℕ) (w : Fin n → ℝ) : 0 ≤ Z k w :=
    add_nonneg (gaussianGridExponential_nonneg t a k w) (gaussianGridExponential_nonneg t (-a) k w)
  have hc (k : Fin (n + 1)) (w : Fin n → ℝ) (hw : w ∈ B k) : c ≤ Z k w := by
    rcases le_abs.mp (show u ≤ |gridPartialSum w k| from hw.1) with h | h
    · have h₁ := Real.exp_le_exp.mpr
        (sub_le_sub_right (mul_le_mul_of_nonneg_left h ha) (a ^ 2 * (t (Fin.last n) - t 0)))
      exact h₁.trans ((gaussianGridExponential_lower ht a w k).trans
        (le_add_of_nonneg_right (gaussianGridExponential_nonneg t (-a) k w)))
    · have h₁ : a * u ≤ (-a) * gridPartialSum w k := by
        simpa only [mul_neg, neg_mul] using mul_le_mul_of_nonneg_left h ha
      have h₂ := Real.exp_le_exp.mpr (sub_le_sub_right h₁ (a ^ 2 * (t (Fin.last n) - t 0)))
      have h₃ := gaussianGridExponential_lower ht (-a) w k
      rw [neg_sq] at h₃
      exact h₂.trans (h₃.trans (le_add_of_nonneg_left (gaussianGridExponential_nonneg t a k w)))
  have hpart (k : Fin (n + 1)) :
      c * (gaussianIncrementMeasure t).real (B k) ≤
        ∫ w in B k, Z n w ∂gaussianIncrementMeasure t := by
    calc
      _ = ∫ _ in B k, c ∂gaussianIncrementMeasure t := by
        rw [setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ ∫ w in B k, Z k.val w ∂gaussianIncrementMeasure t :=
        setIntegral_mono_on (integrable_const _) (hmart.integrable _).integrableOn (hBm k) (hc k)
      _ = _ := hmart.setIntegral_eq (Nat.le_of_lt_succ k.isLt) (hB k)
  change c * _ ≤ _
  rw [he, measureReal_iUnion_fintype hd hBm, Finset.mul_sum]
  calc
    _ ≤ ∑ k, ∫ w in B k, Z n w ∂gaussianIncrementMeasure t :=
      Finset.sum_le_sum fun k _ => hpart k
    _ = ∫ w in ⋃ k, B k, Z n w ∂gaussianIncrementMeasure t :=
      (integral_iUnion_fintype hBm hd (fun _ => (hmart.integrable _).integrableOn)).symm
    _ ≤ ∫ w, Z n w ∂gaussianIncrementMeasure t :=
      setIntegral_le_integral (hmart.integrable _) (Eventually.of_forall (hz n))
    _ = 2 := by
      unfold Z
      rw [integral_add (gaussianGridExponential_integrable t a n)
        (gaussianGridExponential_integrable t (-a) n),
        gaussianGridExponential_integral ht, gaussianGridExponential_integral ht]
      norm_num

end KPZDirectedLandscape.KPZFixedPoint
