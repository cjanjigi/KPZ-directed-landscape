module

public import KPZDirectedLandscape.Frozen.Defs.MqrExtendedKernel
public import KPZDirectedLandscape.KPZFixedPoint.Scaling.ScaledHits
import KPZDirectedLandscape.KPZFixedPoint.AiryHit.GaussianHit
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
Positive reparametrization preserves the Airy ray and the first-hit tests.
Two Airy factors and the common-height integral give one inverse height
scale in each entry of the one-point kernel.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace KPZDirectedLandscape.KPZFixedPoint

private theorem scale_airyRay {c : ℝ} (hc : 0 < c) (u : ℝ) :
    airyRay (c * u) = (c : ℂ) * airyRay u := by
  simp only [airyRay, abs_mul, abs_of_pos hc]
  push_cast
  ring

private theorem scale_airyTangent {c : ℝ} (hc : 0 < c) (u : ℝ) :
    airyRayTangent (c * u) = airyRayTangent u := by
  have hs : c * u < 0 ↔ u < 0 := by
    simpa only [mul_zero] using (mul_lt_mul_iff_right₀ hc : c * u < c * 0 ↔ u < 0)
  simp only [airyRayTangent, hs]

private theorem scale_airyKernel (q : TASEP.Positive) (x a z v : ℝ) :
    airyKernel ⟨q.val ^ 3, pow_pos q.property _⟩ x z v =
      q.val⁻¹ * airyKernel ⟨1, zero_lt_one⟩ (x / q.val ^ 2)
        ((z - a) / q.val) ((v - a) / q.val) := by
  let c := q.val⁻¹
  have hc : 0 < c := inv_pos.mpr q.property
  let F := airyIntegrand ⟨q.val ^ 3, pow_pos q.property _⟩ x z v
  let G := airyIntegrand ⟨1, zero_lt_one⟩ (x / q.val ^ 2)
    ((z - a) / q.val) ((v - a) / q.val)
  have he (u : ℝ) : F (c * u) = G u := by
    dsimp only [F, G, airyIntegrand]
    rw [scale_airyRay hc, scale_airyTangent hc]
    simp only [Complex.ofReal_one, one_mul]
    congr 3
    dsimp [c]
    push_cast
    have hq : (q.val : ℂ) ≠ 0 := by exact_mod_cast q.property.ne'
    field_simp
    ring
  have hI : (∫ u, F (c * u)) = ∫ u, G u :=
    integral_congr_ae (Eventually.of_forall he)
  rw [Measure.integral_comp_mul_left, abs_of_pos (inv_pos.mpr hc)] at hI
  have hF : (∫ u, F u) = c • ∫ u, G u := by
    rw [← hI, smul_smul, mul_inv_cancel₀ hc.ne', one_smul]
  change (∫ u, F u).re = c * (∫ u, G u).re
  rw [hF, Complex.smul_re, smul_eq_mul]

private theorem scale_hitIntegrand (q : TASEP.Positive) (a : ℝ) (h : FiniteWedge)
    (left : Bool) (x z v : ℝ) (i : h.sites) (w : h.sites → ℝ) :
    hittingAiryIntegrand h left ⟨q.val ^ 3, pow_pos q.property _⟩ x z v i w =
      q.val⁻¹ * hittingAiryIntegrand (rescaleWedge q 0 a h) left ⟨1, zero_lt_one⟩
        (x / q.val ^ 2) ((z - a) / q.val) ((v - a) / q.val)
        (scalingWedgeSite q 0 a h i) (scalingGrid q a h w) := by
  classical
  let e := scalingWedgeSite q 0 a h
  let H := rescaleWedge q 0 a h
  let t (j : h.sites) := sideDistance left j
  let T (j : H.sites) := sideDistance left j
  let X (j : h.sites) := z + gridBrownian h.sites w j
  let Y (j : H.sites) := (z - a) / q.val + gridBrownian H.sites (scalingGrid q a h w) j
  have hq2 := pow_pos q.property 2
  have ht (j : h.sites) : T (e j) = t j / q.val ^ 2 := by
    change sideDistance left (scalingWedgeSite q 0 a h j).val = _
    rw [scalingWedgeSite_val, sub_zero]
    cases left <;> simp [t, sideDistance, neg_div]
  have hY (j : h.sites) : Y (e j) = (X j - a) / q.val := by
    dsimp only [Y, X, H, e]
    rw [scalingGrid_height, ← add_div]
    ring_nf
  have hh (j : h.sites) : H.height (e j) = (h.height j - a) / q.val :=
    scalingWedgeSite_height q 0 a h j
  have hn (j : h.sites) : 0 ≤ T (e j) ↔ 0 ≤ t j := by
    rw [ht, le_div_iff₀ hq2, zero_mul]
  have hl (j : h.sites) : T (e j) < T (e i) ↔ t j < t i := by
    rw [ht, ht, div_lt_div_iff_of_pos_right hq2]
  have hhit : Y (e i) ≤ H.height (e i) ↔ X i ≤ h.height i := by
    rw [hY, hh, div_le_div_iff_of_pos_right q.property, sub_le_sub_iff_right]
  have hearlier :
      (∀ j : H.sites, 0 ≤ T j → T j < T (e i) → H.height j < Y j) ↔
      (∀ j : h.sites, 0 ≤ t j → t j < t i → h.height j < X j) := by
    have hs (j : h.sites) : H.height (e j) < Y (e j) ↔ h.height j < X j := by
      rw [hY, hh, div_lt_div_iff_of_pos_right q.property, sub_lt_sub_iff_right]
    constructor
    · intro he j hj hj'
      exact (hs j).mp (he (e j) ((hn j).mpr hj) ((hl j).mpr hj'))
    · intro he j hj hj'
      obtain ⟨k, rfl⟩ := e.surjective j
      exact (hs k).mpr (he k ((hn k).mp hj) ((hl k).mp hj'))
  change (if 0 ≤ t i ∧ X i ≤ h.height i ∧
      (∀ j : h.sites, 0 ≤ t j → t j < t i → h.height j < X j)
      then airyKernel _ (x - t i) (X i) v else 0) = q.val⁻¹ *
    (if 0 ≤ T (e i) ∧ Y (e i) ≤ H.height (e i) ∧
      (∀ j : H.sites, 0 ≤ T j → T j < T (e i) → H.height j < Y j)
      then airyKernel _ (x / q.val ^ 2 - T (e i)) (Y (e i)) ((v - a) / q.val) else 0)
  simp only [hn, hhit, hearlier]
  split_ifs
  · rw [scale_airyKernel q _ a, ht, hY, sub_div]
  · rw [mul_zero]

private theorem scale_hittingKernel (q : TASEP.Positive) (a : ℝ) (h : FiniteWedge)
    (left : Bool) (x z v : ℝ) :
    hittingAiryKernel h left ⟨q.val ^ 3, pow_pos q.property _⟩ x z v =
      q.val⁻¹ * hittingAiryKernel (rescaleWedge q 0 a h) left ⟨1, zero_lt_one⟩
        (x / q.val ^ 2) ((z - a) / q.val) ((v - a) / q.val) := by
  classical
  rw [hittingAiryKernel, hittingAiryKernel, Finset.mul_sum]
  apply Fintype.sum_equiv (scalingWedgeSite q 0 a h)
  intro i
  let g := hittingAiryIntegrand (rescaleWedge q 0 a h) left ⟨1, zero_lt_one⟩
    (x / q.val ^ 2) ((z - a) / q.val) ((v - a) / q.val) (scalingWedgeSite q 0 a h i)
  have hg : Integrable g (gridGaussian (rescaleWedge q 0 a h).sites) :=
    integrable_mqr_hittingAiryIntegrand _ _ _ _ _ _ _
  have hm := scalingGrid_map q a h
  calc
    _ = ∫ w, q.val⁻¹ * g (scalingGrid q a h w) ∂gridGaussian h.sites :=
      integral_congr_ae (Eventually.of_forall (scale_hitIntegrand q a h left x z v i))
    _ = _ := by
      rw [integral_const_mul, ← integral_map hm.measurable.aemeasurable, hm.map_eq]
      rw [hm.map_eq]
      exact hg.aestronglyMeasurable

private theorem scale_heightIntegrand (q : TASEP.Positive) (a : ℝ) (h : FiniteWedge)
    (u v : Fin 1 × ℝ) (z : ℝ) :
    mqrHeightIntegrand h ⟨q.val ^ 3, pow_pos q.property _⟩ (fun _ => 0) u v z =
      q.val⁻¹ ^ 2 * mqrHeightIntegrand (rescaleWedge q 0 a h) ⟨1, zero_lt_one⟩
        (fun _ => 0) (u.1, (u.2 - a) / q.val) (v.1, (v.2 - a) / q.val)
        ((z - a) / q.val) := by
  simp only [mqrHeightIntegrand, neg_zero]
  rw [scale_hittingKernel q a, scale_hittingKernel q a, scale_airyKernel q _ a,
    scale_airyKernel q _ a, zero_div]
  ring

/-- At one observation the ordered heat term vanishes, and each entry scales by the
inverse height scale. -/
theorem scalingOnePointKernel (q : TASEP.Positive) (a : ℝ) (h : FiniteWedge)
    (hz : StrictMono (fun _ : Fin 1 => (0 : ℝ))) (u v : Fin 1 × ℝ) :
    mqrExtendedKernel h ⟨q.val ^ 3, pow_pos q.property _⟩ (fun _ => 0) hz u v =
      q.val⁻¹ * mqrExtendedKernel (rescaleWedge q 0 a h) ⟨1, zero_lt_one⟩ (fun _ => 0) hz
        (u.1, (u.2 - a) / q.val) (v.1, (v.2 - a) / q.val) := by
  have htag : ¬ u.1 < v.1 := by rw [Subsingleton.elim u.1 v.1]; exact lt_irrefl _
  simp only [mqrExtendedKernel, orderedHeat, dite_eq_right htag, sub_zero]
  simp_rw [scale_heightIntegrand q a h u v]
  let g := mqrHeightIntegrand (rescaleWedge q 0 a h) ⟨1, zero_lt_one⟩
    (fun _ => 0) (u.1, (u.2 - a) / q.val) (v.1, (v.2 - a) / q.val)
  change (∫ z, q.val⁻¹ ^ 2 * g ((z - a) / q.val)) = q.val⁻¹ * ∫ z, g z
  rw [integral_const_mul]
  have hchange : (∫ z, g ((z - a) / q.val)) = q.val * ∫ z, g z := by
    let f : ℝ → ℝ := fun z => g (q.val⁻¹ * z)
    simp_rw [div_eq_inv_mul, sub_eq_add_neg]
    change (∫ z, f (z + -a)) = _
    rw [integral_add_right_eq_self]
    change (∫ z, g (q.val⁻¹ * z)) = _
    rw [Measure.integral_comp_mul_left, inv_inv, abs_of_pos q.property, smul_eq_mul]
  rw [hchange]
  field_simp

end KPZDirectedLandscape.KPZFixedPoint
