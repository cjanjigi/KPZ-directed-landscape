module

public import KPZDirectedLandscape.KPZFixedPoint.Recenter.Rightmost
public import KPZDirectedLandscape.KPZFixedPoint.Recenter.WedgeCoordinates
import KPZDirectedLandscape.KPZFixedPoint.Scaling.ScaledAiry
import KPZDirectedLandscape.KPZFixedPoint.Domains.Admissibility
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.WithDensity

/-!
The affine change of height transports each tagged half-line. The Jacobian
cancels the determinant scaling in every certified order, including zero.
The only external theorem input is horizontal translation.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace KPZDirectedLandscape.KPZFixedPoint

private theorem scale_taggedMeasure {m : ℕ} (q : TASEP.Positive) (a : ℝ)
    (b : Fin m → ℝ) :
    (fredholmMeasure b).map (fun z => (z.1, (z.2 - a) / q.val)) =
      ENNReal.ofReal q.val • fredholmMeasure (fun i => (b i - a) / q.val) := by
  let f : ℝ → ℝ := fun z => (z - a) / q.val
  let g : Fin m × ℝ → Fin m × ℝ := Prod.map id f
  have hf : Measurable f := by dsimp [f]; fun_prop
  have hg : Measurable g := measurable_id.prodMap hf
  let S := {v : Fin m × ℝ | (b v.1 - a) / q.val < v.2}
  have hS : MeasurableSet S := by
    apply measurableSet_lt _ measurable_snd
    exact (measurable_of_finite (fun i : Fin m => (b i - a) / q.val)).comp measurable_fst
  have hp : g ⁻¹' S = {v | b v.1 < v.2} := by
    ext z
    change (b z.1 - a) / q.val < (z.2 - a) / q.val ↔ b z.1 < z.2
    rw [div_lt_div_iff_of_pos_right q.property, sub_lt_sub_iff_right]
  have hvol : (volume : Measure ℝ).map f = ENNReal.ofReal q.val • volume := by
    have he : f = (q.val⁻¹ * ·) ∘ (· + -a) := by
      funext z
      simp only [f, Function.comp_apply, div_eq_inv_mul, sub_eq_add_neg]
    rw [he, ← Measure.map_map (measurable_const_mul _) (measurable_add_const _),
      map_add_right_eq_self, Real.map_volume_mul_left (inv_ne_zero q.property.ne'),
      inv_inv, abs_of_pos q.property]
  change ((Measure.count.prod volume).restrict {v | b v.1 < v.2}).map g =
    ENNReal.ofReal q.val • (Measure.count.prod volume).restrict S
  rw [← hp, ← Measure.restrict_map hg hS]
  change (((Measure.count : Measure (Fin m)).prod volume).map (Prod.map id f)).restrict S = _
  rw [← Measure.map_prod_map _ _ measurable_id hf, Measure.map_id, hvol,
    Measure.prod_smul_right, Measure.restrict_smul]

private theorem scale_tupleMeasure (q : TASEP.Positive) (a b : ℝ) (n : ℕ) :
    (fredholmMinorMeasure (fun _ : Fin 1 => b) n).map
        (fun z i => ((z i).1, ((z i).2 - a) / q.val)) =
      (ENNReal.ofReal q.val) ^ n • fredholmMinorMeasure (fun _ => (b - a) / q.val) n := by
  let μ := fredholmMeasure (fun _ : Fin 1 => b)
  let ν := fredholmMeasure (fun _ : Fin 1 => (b - a) / q.val)
  let f : Fin 1 × ℝ → Fin 1 × ℝ := fun z => (z.1, (z.2 - a) / q.val)
  let c := ENNReal.ofReal q.val
  have hf : Measurable f := by dsimp [f]; fun_prop
  have hm : μ.map f = c • ν := scale_taggedMeasure q a _
  have : SigmaFinite ν := Fredholm.sigmaFinite_fredholmMeasure (fun _ : Fin 1 => (b - a) / q.val)
  have : SigmaFinite (c • ν) := by
    have hc : c ≠ ⊤ := ENNReal.ofReal_ne_top
    rw [← ENNReal.coe_toNNReal hc]
    change SigmaFinite (c.toNNReal • ν)
    infer_instance
  have hσ : SigmaFinite (μ.map f) := hm ▸ inferInstance
  change (Measure.pi (fun _ : Fin n => μ)).map (fun z i => f (z i)) =
    c ^ n • Measure.pi (fun _ : Fin n => ν)
  rw [Measure.pi_map_pi (hμ := fun _ => hσ) (fun _ => hf.aemeasurable)]
  simp only [hm]
  apply Measure.pi_eq
  intro s _hs
  rw [Measure.smul_apply, Measure.pi_pi, smul_eq_mul]
  simp only [Measure.smul_apply, smul_eq_mul, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]

private theorem scale_minorIntegral (q : TASEP.Positive) (a b : ℝ) (n : ℕ)
    (K L : (Fin 1 × ℝ) → (Fin 1 × ℝ) → ℝ)
    (hK : ∀ u v, K u v = q.val⁻¹ * L (u.1, (u.2 - a) / q.val) (v.1, (v.2 - a) / q.val))
    (hL : Integrable (fredholmMinor L) (fredholmMinorMeasure (fun _ => (b - a) / q.val) n)) :
    (∫ z, fredholmMinor K z ∂fredholmMinorMeasure (fun _ => b) n) =
      ∫ z, fredholmMinor L z ∂fredholmMinorMeasure (fun _ => (b - a) / q.val) n := by
  let μ := fredholmMinorMeasure (fun _ : Fin 1 => b) n
  let ν := fredholmMinorMeasure (fun _ : Fin 1 => (b - a) / q.val) n
  let f : (Fin n → Fin 1 × ℝ) → (Fin n → Fin 1 × ℝ) :=
    fun z i => ((z i).1, ((z i).2 - a) / q.val)
  have hf : Measurable f := by
    apply Measurable.of_eval
    intro i
    dsimp [f]
    fun_prop
  have hm : μ.map f = (ENNReal.ofReal q.val) ^ n • ν := scale_tupleMeasure q a b n
  have hLm : AEStronglyMeasurable (fredholmMinor L) (μ.map f) := by
    rw [hm]
    exact hL.aestronglyMeasurable.smul_measure _
  have hminor (z : Fin n → Fin 1 × ℝ) :
      fredholmMinor K z = q.val⁻¹ ^ n * fredholmMinor L (f z) := by
    have hmat : (Matrix.of fun i j => K (z i) (z j)) =
        q.val⁻¹ • (Matrix.of fun i j => L (f z i) (f z j)) := by
      ext i j
      exact hK (z i) (z j)
    rw [fredholmMinor, hmat, Matrix.det_smul, Fintype.card_fin, fredholmMinor]
  calc
    _ = ∫ z, q.val⁻¹ ^ n * fredholmMinor L (f z) ∂μ :=
      integral_congr_ae (Eventually.of_forall hminor)
    _ = q.val⁻¹ ^ n * ∫ z, fredholmMinor L z ∂μ.map f := by
      rw [integral_const_mul, integral_map hf.aemeasurable hLm]
    _ = _ := by
      rw [hm, integral_smul_measure, ENNReal.toReal_pow, ENNReal.toReal_ofReal q.property.le,
        smul_eq_mul, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ q.property.ne', one_pow, one_mul]

private theorem scale_centeredCdf (q : TASEP.Positive) (h : FiniteWedge) (a b : ℝ) :
    mqrCdfOne h ⟨q.val ^ 3, pow_pos q.property _⟩ 0 b =
      mqrCdfOne (rescaleWedge q 0 a h) ⟨1, zero_lt_one⟩ 0 ((b - a) / q.val) := by
  let hz : StrictMono (fun _ : Fin 1 => (0 : ℝ)) :=
    fun _ _ hij => (hij.ne (Subsingleton.elim _ _)).elim
  let H := rescaleWedge q 0 a h
  let K := mqrExtendedKernel h ⟨q.val ^ 3, pow_pos q.property _⟩ (fun _ => 0) hz
  let L := mqrExtendedKernel H ⟨1, zero_lt_one⟩ (fun _ => 0) hz
  let b₁ : Fin 1 → ℝ := fun _ => (b - a) / q.val
  let b₀ : Fin 1 → ℝ := fun _ => b
  let : SigmaFinite (fredholmMeasure b₀) := Fredholm.sigmaFinite_fredholmMeasure b₀
  let : SigmaFinite (fredholmMeasure b₁) := Fredholm.sigmaFinite_fredholmMeasure b₁
  have hK (n : ℕ) : Integrable (fredholmMinor K) (fredholmMinorMeasure b₀ n) :=
    (isAdmissible_mqrExtendedKernel h ⟨q.val ^ 3, pow_pos q.property _⟩ _ hz b₀).integrable_minor n
  have hL (n : ℕ) : Integrable (fredholmMinor L) (fredholmMinorMeasure b₁ n) :=
    (isAdmissible_mqrExtendedKernel H ⟨1, zero_lt_one⟩ _ hz b₁).integrable_minor n
  unfold mqrCdfOne
  rw [mqrCdf_eq_tsum_fredholmTerm _ _ _ hz b₀ hK, mqrCdf_eq_tsum_fredholmTerm _ _ _ hz b₁ hL]
  apply tsum_congr
  intro n
  unfold fredholmTerm
  rw [scale_minorIntegral q a b n K L (scalingOnePointKernel q a h hz) (hL n)]

private theorem scale_wedge_ext {h H : FiniteWedge} (hs : h.sites = H.sites)
    (hh : ∀ (i : h.sites) (j : H.sites), i.val = j.val → h.height i = H.height j) : h = H := by
  cases h with
  | mk s hne f =>
    cases H with
    | mk S Hne F =>
      change s = S at hs
      subst S
      have he : f = F := funext fun i => hh i i rfl
      subst F
      rfl

private theorem scale_wedge_translate (q : TASEP.Positive) (h : FiniteWedge) (x a : ℝ) :
    rescaleWedge q 0 a (rescaleWedge ⟨1, zero_lt_one⟩ x 0 h) = rescaleWedge q x a h := by
  classical
  let U := rescaleWedge ⟨1, zero_lt_one⟩ x 0 h
  apply scale_wedge_ext
  · change U.sites.image (fun y => (y - 0) / q.val ^ 2) =
      h.sites.image (fun y => (y - x) / q.val ^ 2)
    rw [rescaleWedge_one_sites, Finset.image_image]
    simp only [Function.comp_def, sub_zero]
  · intro i j hij
    obtain ⟨i₀, rfl⟩ := (scalingWedgeSite q 0 a U).surjective i
    obtain ⟨k, rfl⟩ := (scalingWedgeSite ⟨1, zero_lt_one⟩ x 0 h).surjective i₀
    rw [scalingWedgeSite_height, scalingWedgeSite_height, sub_zero, div_one]
    have hj : j = scalingWedgeSite q x a h k := by
      apply Subtype.ext
      rw [← hij, scalingWedgeSite_val, scalingWedgeSite_val, scalingWedgeSite_val]
      simp only [one_pow, div_one, sub_zero]
    rw [hj, scalingWedgeSite_height]

/-- Translation, vertical shift, and 1:2:3 scaling of the one-point CDF,
given horizontal translation of the finite-wedge CDF. -/
theorem mqrCdfOne_rescale_of_inputs
    (h_mqrCdf_translate : ∀ {m : ℕ} (h : FiniteWedge) (r : TASEP.Positive)
      (x : ℝ) (ξ : Fin m → ℝ) (hξ : StrictMono ξ) (b : Fin m → ℝ),
      mqrCdf h r ξ hξ b =
        mqrCdf (rescaleWedge ⟨1, zero_lt_one⟩ x 0 h) r (fun i => ξ i - x)
          (fun _ _ hij => sub_lt_sub_right (hξ hij) x) b)
    (q : TASEP.Positive) (h : FiniteWedge) (x a b : ℝ) :
    mqrCdfOne h ⟨q.val ^ 3, pow_pos q.property _⟩ x b =
      mqrCdfOne (rescaleWedge q x a h) ⟨1, zero_lt_one⟩ 0 ((b - a) / q.val) := by
  have ht : mqrCdfOne h ⟨q.val ^ 3, pow_pos q.property _⟩ x b =
      mqrCdfOne (rescaleWedge ⟨1, zero_lt_one⟩ x 0 h) ⟨q.val ^ 3, pow_pos q.property _⟩ 0 b := by
    simpa only [mqrCdfOne, sub_self] using
      h_mqrCdf_translate h ⟨q.val ^ 3, pow_pos q.property _⟩ x (fun _ : Fin 1 => x)
        (fun _ _ hij => (hij.ne (Subsingleton.elim _ _)).elim) (fun _ => b)
  rw [ht, scale_centeredCdf, scale_wedge_translate]

end KPZDirectedLandscape.KPZFixedPoint
