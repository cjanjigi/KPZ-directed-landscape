module

public import KPZDirectedLandscape.KPZFixedPoint.SiteContinuity.NullTests
public import KPZDirectedLandscape.Frozen.Defs.MqrExtendedKernel
import KPZDirectedLandscape.KPZFixedPoint.AiryHit.GaussianHit
import KPZDirectedLandscape.KPZFixedPoint.Domains.HitProduct
import KPZDirectedLandscape.KPZFixedPoint.Recenter.Rightmost
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
Pointwise kernel convergence at a common right anchor. Compact bounds on the
Airy parameters give a common vertical contour. On each first-hit event the
height is bounded above, giving a constant majorant on the Gaussian sample space.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace KPZDirectedLandscape.KPZFixedPoint

private noncomputable def siteAiryContourConstant (r : TASEP.Positive) (T d : ℝ) : ℝ :=
  Real.exp (r.val * d ^ 3 / 3 + T * d ^ 2) / (2 * Real.pi)

private noncomputable def siteAiryGaussian (t : ℝ) : ℝ := Real.exp (-(t ^ 2))

private theorem siteAiryGaussian_integrable : Integrable siteAiryGaussian := by
  unfold siteAiryGaussian
  simpa only [neg_one_mul] using
    (integrable_exp_neg_mul_sq (b := 1) zero_lt_one)

private theorem siteAiry_vertical_bound (r : TASEP.Positive) (T d q z v t : ℝ)
    (hgap : 1 ≤ r.val * d - T) (hq : |q| ≤ T) :
    ‖mqrVerticalIntegrand r q z v d t‖ ≤
      (siteAiryContourConstant r T d * Real.exp (d * (z - v))) * siteAiryGaussian t := by
  rw [norm_mqrVerticalIntegrand]
  apply mul_le_mul _ _ (Real.exp_pos _).le (by unfold siteAiryContourConstant; positivity)
  · rw [siteAiryContourConstant, div_mul_eq_mul_div, ← Real.exp_add]
    apply div_le_div_of_nonneg_right _ Real.two_pi_pos.le
    apply Real.exp_le_exp.mpr
    have hh := mul_le_mul_of_nonneg_right (abs_le.mp hq).2 (sq_nonneg d)
    linarith only [hh]
  · apply Real.exp_le_exp.mpr
    have hdecay : 1 ≤ r.val * d + q := by linarith only [hgap, (abs_le.mp hq).1]
    have hh := mul_le_mul_of_nonneg_right hdecay (sq_nonneg t)
    linarith only [hh]

private theorem siteAiry_uniform_bound (r : TASEP.Positive) (T : ℝ) (hT : 0 ≤ T) :
    ∃ C d : ℝ, 0 ≤ C ∧ 0 < d ∧ ∀ q z v, |q| ≤ T →
      ‖airyKernel r q z v‖ ≤ C * Real.exp (d * (z - v)) := by
  let d := (T + 1) / r.val
  have hd : 0 < d := div_pos (by linarith only [hT]) r.property
  have hgap : 1 ≤ r.val * d - T := by
    dsimp only [d]
    rw [mul_div_cancel₀ _ r.property.ne']
    linarith
  refine ⟨siteAiryContourConstant r T d * ∫ t, siteAiryGaussian t, d,
    mul_nonneg (by unfold siteAiryContourConstant; positivity)
      (integral_nonneg fun _ => (Real.exp_pos _).le), hd, fun q z v hq => ?_⟩
  have hdecay : 0 < r.val * d + q := by linarith only [hgap, (abs_le.mp hq).1]
  rw [airyKernel, integral_mqrAiryIntegrand_eq_vertical r q z v d hd hdecay]
  calc
    _ ≤ ‖∫ t, mqrVerticalIntegrand r q z v d t‖ := Complex.abs_re_le_norm _
    _ ≤ ∫ t, ‖mqrVerticalIntegrand r q z v d t‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ t, (siteAiryContourConstant r T d * Real.exp (d * (z - v))) * siteAiryGaussian t :=
      integral_mono (integrable_mqrVerticalIntegrand r q z v d hdecay).norm
        (siteAiryGaussian_integrable.const_mul _) (siteAiry_vertical_bound r T d q z v · hgap hq)
    _ = _ := by rw [integral_const_mul]; ring

private theorem siteAiry_eq_vertical (r : TASEP.Positive) (q z v d : ℝ)
    (hd : 0 < d) (hdecay : 0 < r.val * d + q) :
    airyKernel r q z v = (∫ t, mqrVerticalIntegrand r q z v d t).re := by
  rw [airyKernel, integral_mqrAiryIntegrand_eq_vertical r q z v d hd hdecay]

private theorem siteAiry_vertical_tendsto (r : TASEP.Positive) (q Z : ℕ → ℝ)
    (q₀ Z₀ v d t : ℝ) (hq : Tendsto q atTop (𝓝 q₀)) (hZ : Tendsto Z atTop (𝓝 Z₀)) :
    Tendsto (fun k => mqrVerticalIntegrand r (q k) (Z k) v d t) atTop
      (𝓝 (mqrVerticalIntegrand r q₀ Z₀ v d t)) := by
  let f (p : ℝ × ℝ) := mqrVerticalIntegrand r p.1 p.2 v d t
  have hc : Continuous f := by
    unfold f mqrVerticalIntegrand mqrContour
    fun_prop
  have hc' : ContinuousAt f (q₀, Z₀) := hc.continuousAt
  change Tendsto (f ∘ fun k => (q k, Z k)) atTop (𝓝 (f (q₀, Z₀)))
  exact hc'.tendsto.comp (hq.prodMk_nhds hZ)

private theorem siteAiry_tendsto (r : TASEP.Positive) (q Z : ℕ → ℝ) (q₀ Z₀ v : ℝ)
    (hq : Tendsto q atTop (𝓝 q₀)) (hZ : Tendsto Z atTop (𝓝 Z₀)) :
    Tendsto (fun k => airyKernel r (q k) (Z k) v) atTop (𝓝 (airyKernel r q₀ Z₀ v)) := by
  let T := |q₀| + 1
  let d := (T + 1) / r.val
  let H := Z₀ + 1
  have hd : 0 < d := div_pos (by dsimp [T]; positivity) r.property
  have hgap : 1 ≤ r.val * d - T := by
    dsimp only [d]
    rw [mul_div_cancel₀ _ r.property.ne']
    linarith
  have hqT : ∀ᶠ k in atTop, |q k| ≤ T :=
    (hq.abs.eventually_lt_const (lt_add_one _)).mono fun _ hk => hk.le
  have hZH : ∀ᶠ k in atTop, Z k ≤ H :=
    (hZ.eventually_lt_const (lt_add_one _)).mono fun _ hk => hk.le
  have hdecay (s : ℝ) (hs : |s| ≤ T) : 0 < r.val * d + s := by
    linarith only [hgap, (abs_le.mp hs).1]
  let B := siteAiryContourConstant r T d * Real.exp (d * (H - v))
  have hB : 0 ≤ siteAiryContourConstant r T d := by unfold siteAiryContourConstant; positivity
  have ht : Tendsto (fun k => ∫ t, mqrVerticalIntegrand r (q k) (Z k) v d t) atTop
      (𝓝 (∫ t, mqrVerticalIntegrand r q₀ Z₀ v d t)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun t => B * siteAiryGaussian t)
    · filter_upwards [hqT] with k hk
      exact (integrable_mqrVerticalIntegrand r (q k) (Z k) v d
        (hdecay _ hk)).aestronglyMeasurable
    · filter_upwards [hqT, hZH] with k hk hZk
      refine Eventually.of_forall fun t => (siteAiry_vertical_bound r T d _ _ v t hgap hk).trans ?_
      apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
        (sub_le_sub_right hZk v) hd.le)) hB
    · exact siteAiryGaussian_integrable.const_mul _
    · exact Eventually.of_forall fun t => siteAiry_vertical_tendsto r q Z q₀ Z₀ v d t hq hZ
  rw [siteAiry_eq_vertical r q₀ Z₀ v d hd (hdecay q₀ (le_of_lt (lt_add_one _)))]
  refine (Complex.continuous_re.continuousAt.tendsto.comp ht).congr' ?_
  filter_upwards [hqT] with k hk
  exact (siteAiry_eq_vertical r (q k) (Z k) v d hd (hdecay _ hk)).symm

private theorem siteAiry_hit_tendsto {n : ℕ}
    (x a : ℕ → Fin (n + 1) → ℝ) (x₀ a₀ : Fin (n + 1) → ℝ)
    (hx : ∀ k, StrictMono (x k)) (hx₀ : StrictMono x₀)
    (hn : ∀ k i, x k i < 0) (hn₀ : ∀ i, x₀ i < 0)
    (hcx : Tendsto x atTop (𝓝 x₀)) (hca : Tendsto a atTop (𝓝 a₀))
    (R M : ℝ) (hR : 0 ≤ R) (hb : ∀ k i, |x k i| ≤ R ∧ a k i ≤ M)
    (r : TASEP.Positive) (q z v : ℝ)
    (hz : ∀ᵐ w ∂siteStandardGaussian n, ∀ i, z + siteGridDisplacement x₀ w i ≠ a₀ i) :
    Tendsto (fun k => hittingAiryKernel (indexedWedge (x k) (a k)) true r q z v)
      atTop (𝓝 (hittingAiryKernel (indexedWedge x₀ a₀) true r q z v)) := by
  let F (k : ℕ) (i : Fin (n + 1)) (w : Fin (n + 1) → ℝ) :=
    hittingAiryIntegrand (indexedWedge (x k) (a k)) true r q z v
      (indexedWedgeEquiv (hx k).injective i) (siteGridSample (hx k).injective w)
  let F₀ (i : Fin (n + 1)) (w : Fin (n + 1) → ℝ) :=
    hittingAiryIntegrand (indexedWedge x₀ a₀) true r q z v
      (indexedWedgeEquiv hx₀.injective i) (siteGridSample hx₀.injective w)
  have he (y c : Fin (n + 1) → ℝ) (hy : StrictMono y) (hyneg : ∀ i, y i < 0) :
      hittingAiryKernel (indexedWedge y c) true r q z v =
        ∑ i, ∫ w, hittingAiryIntegrand (indexedWedge y c) true r q z v
          (indexedWedgeEquiv hy.injective i) (siteGridSample hy.injective w)
          ∂siteStandardGaussian n := by
    rw [hittingAiryKernel, ← (indexedWedgeEquiv (a := c) hy.injective).sum_comp]
    apply Finset.sum_congr rfl
    intro i _
    have hp := siteGridSample_measurePreserving (a := c) hy hyneg
    have hm := (integrable_mqr_hittingAiryIntegrand (indexedWedge y c) true r q z v
      (indexedWedgeEquiv hy.injective i)).aestronglyMeasurable
    rw [← integral_map hp.measurable.aemeasurable (hp.map_eq.symm ▸ hm), hp.map_eq]
  simp_rw [he (x _) (a _) (hx _) (hn _), he x₀ a₀ hx₀ hn₀]
  change Tendsto (fun k => ∑ i, ∫ w, F k i w ∂siteStandardGaussian n) atTop
    (𝓝 (∑ i, ∫ w, F₀ i w ∂siteStandardGaussian n))
  refine tendsto_finsetSum _ fun i _ => ?_
  obtain ⟨C, d, hC, hd, hc⟩ := siteAiry_uniform_bound r (|q| + R)
    (add_nonneg (abs_nonneg _) hR)
  apply tendsto_integral_filter_of_dominated_convergence
    (fun _ => C * Real.exp (d * (M - v)))
  · refine Eventually.of_forall fun k => ?_
    have hp := siteGridSample_measurePreserving (a := a k) (hx k) (hn k)
    exact (integrable_mqr_hittingAiryIntegrand (indexedWedge (x k) (a k)) true r q z v
      (indexedWedgeEquiv (hx k).injective i)).aestronglyMeasurable.comp_measurePreserving hp
  · refine Eventually.of_forall fun k => Eventually.of_forall fun w => ?_
    dsimp only [F]
    rw [siteGrid_hittingAiryIntegrand_eq (hx k) (hn k)]
    split_ifs with h
    · exact (hc _ _ _ ((abs_add_le _ _).trans (add_le_add_right (hb k i).1 _))).trans
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
          (sub_le_sub_right (h.1.trans (hb k i).2) v) hd.le)) hC)
    · rw [norm_zero]
      positivity
  · exact integrable_const _
  · filter_upwards [hz] with w hw
    have hevent := siteGrid_firstHit_eventually_iff x a x₀ a₀ hcx hca z w hw
    have hq : Tendsto (fun k => q + x k i) atTop (𝓝 (q + x₀ i)) :=
      tendsto_const_nhds.add ((continuous_apply i).continuousAt.tendsto.comp hcx)
    have hZ : Tendsto (fun k => z + siteGridDisplacement (x k) w i) atTop
        (𝓝 (z + siteGridDisplacement x₀ w i)) :=
      tendsto_const_nhds.add ((siteGridDisplacement_continuous w i).continuousAt.tendsto.comp hcx)
    by_cases h : siteGridFirstHit x₀ a₀ z w i
    · dsimp only [F₀]
      rw [siteGrid_hittingAiryIntegrand_eq hx₀ hn₀, ite_eq_left h]
      refine (siteAiry_tendsto r _ _ _ _ v hq hZ).congr' ?_
      filter_upwards [hevent] with k hk
      dsimp only [F]
      rw [siteGrid_hittingAiryIntegrand_eq (hx k) (hn k), ite_eq_left ((hk i).mpr h)]
    · dsimp only [F₀]
      rw [siteGrid_hittingAiryIntegrand_eq hx₀ hn₀, ite_eq_right h]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hevent] with k hk
      dsimp only [F]
      rw [siteGrid_hittingAiryIntegrand_eq (hx k) (hn k), ite_eq_right ((hk i).not.mpr h)]

/-- The Brownian part converges at every tagged pair, including repeated points. -/
theorem tendsto_indexedWedge_kernel_of_neg {n m : ℕ}
    (x a : ℕ → Fin (n + 1) → ℝ) (x₀ a₀ : Fin (n + 1) → ℝ)
    (hx : ∀ k, StrictMono (x k)) (hx₀ : StrictMono x₀)
    (hn : ∀ k i, x k i < 0) (hn₀ : ∀ i, x₀ i < 0)
    (hcx : Tendsto x atTop (𝓝 x₀)) (hca : Tendsto a atTop (𝓝 a₀))
    (R M : ℝ) (hR : 0 ≤ R) (hb : ∀ k i, |x k i| ≤ R ∧ a k i ≤ M)
    (r : TASEP.Positive) (ξ : Fin m → ℝ) (hξ : StrictMono ξ) (u v : Fin m × ℝ) :
    Tendsto (fun k => mqrExtendedKernel (indexedWedge (x k) (a k)) r ξ hξ u v) atTop
      (𝓝 (mqrExtendedKernel (indexedWedge x₀ a₀) r ξ hξ u v)) := by
  have hsites (y c : Fin (n + 1) → ℝ) (hy : StrictMono y) (hyneg : ∀ i, y i < 0) :
      ∀ p : (indexedWedge y c).sites, p.val ≤ 0 := by
    intro p
    obtain ⟨i, rfl⟩ := (indexedWedgeEquiv (a := c) hy.injective).surjective p
    exact (hyneg i).le
  unfold mqrExtendedKernel
  refine Tendsto.sub_const ?_ _
  obtain ⟨d, C, _, _, hInt, hBound⟩ := exists_mqrHeightIntegrand_envelope (n + 1) R M r ξ
  apply tendsto_integral_filter_of_dominated_convergence
    (fun z => (C * Real.exp (-d * (u.2 + v.2))) * Real.exp (-d * |z|))
  · exact Eventually.of_forall fun k =>
      (integrable_mqr_heightIntegrand (indexedWedge (x k) (a k)) r ξ u v).aestronglyMeasurable
  · refine Eventually.of_forall fun k => Eventually.of_forall fun z => ?_
    apply hBound (indexedWedge (x k) (a k)) ((indexedWedge_card_eq (hx k).injective).le) ?_ u v z
    intro p
    obtain ⟨i, rfl⟩ := (indexedWedgeEquiv (a := a k) (hx k).injective).surjective p
    simpa only [indexedWedgeEquiv_val, indexedWedge_height_equiv] using hb k i
  · exact hInt.const_mul _
  · filter_upwards [siteGrid_ae_no_ties x₀ a₀] with z hz
    simp_rw [mqrHeightIntegrand_eq_left_of_nonpos _ (hsites (x _) (a _) (hx _) (hn _)),
      mqrHeightIntegrand_eq_left_of_nonpos _ (hsites x₀ a₀ hx₀ hn₀)]
    exact (siteAiry_hit_tendsto x a x₀ a₀ hx hx₀ hn hn₀ hcx hca R M hR hb r
      (-ξ u.1) z u.2 hz).mul_const _

end KPZDirectedLandscape.KPZFixedPoint
