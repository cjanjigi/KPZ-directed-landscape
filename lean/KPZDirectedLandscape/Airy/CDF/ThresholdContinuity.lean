module

public import KPZDirectedLandscape.Airy.Admissible.AiryFredholm
import KPZDirectedLandscape.Fredholm.Core.Series
import KPZDirectedLandscape.Fredholm.Envelope.Admissible
import KPZDirectedLandscape.Fredholm.Limit.Dominated
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Continuity of the Airy Fredholm determinant in the threshold

Cutting off both arguments realizes all nearby determinants on a fixed half-line.
The sampled-minor series of MQR (A.1) then converges by a fixed exponential envelope.
-/

public section

namespace KPZDirectedLandscape.Airy

open Filter MeasureTheory Set
open scoped BigOperators ENNReal Topology

private noncomputable def cutoffWeight (t x : ℝ) : ℝ :=
  (Ioi t).indicator (fun _ => 1) x

private noncomputable def cutoffAiry (t x y : ℝ) : ℝ :=
  cutoffWeight t x * cutoffWeight t y * airyGramKernel x y

private theorem cutoffAiry_bound {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ x y, ‖airyGramKernel x y‖ ≤ C * Real.exp (-x) * Real.exp (-y))
    (t x y : ℝ) : ‖cutoffAiry t x y‖ ≤ C * Real.exp (-x) * Real.exp (-y) := by
  by_cases hx : x ∈ Ioi t
  · by_cases hy : y ∈ Ioi t
    · simpa only [cutoffAiry, cutoffWeight, indicator_of_mem hx, indicator_of_mem hy,
        one_mul] using hbound x y
    · simp only [cutoffAiry, cutoffWeight, indicator_of_notMem hy, mul_zero, zero_mul,
        norm_zero]
      exact mul_nonneg (mul_nonneg hC (Real.exp_pos _).le) (Real.exp_pos _).le
  · simp only [cutoffAiry, cutoffWeight, indicator_of_notMem hx, zero_mul, norm_zero]
    exact mul_nonneg (mul_nonneg hC (Real.exp_pos _).le) (Real.exp_pos _).le

private theorem cutoffAiry_stronglyMeasurable (t : ℝ) :
    StronglyMeasurable (Function.uncurry (cutoffAiry t)) := by
  have hw : Measurable (cutoffWeight t) :=
    measurable_const.indicator measurableSet_Ioi
  exact ((hw.comp measurable_fst).stronglyMeasurable.mul
    (hw.comp measurable_snd).stronglyMeasurable).mul
      continuous_airyGramKernel.stronglyMeasurable

private theorem cutoffWeight_eventually_eq {s x : ℝ} (hx : x ≠ s) :
    ∀ᶠ t in 𝓝 s, cutoffWeight t x = cutoffWeight s x := by
  rcases lt_or_gt_of_ne hx with hxs | hsx
  · filter_upwards [Ioi_mem_nhds hxs] with t ht
    have hxt : x ∉ Ioi t := not_lt_of_ge (le_of_lt ht)
    have hxs' : x ∉ Ioi s := not_lt_of_ge hxs.le
    simp only [cutoffWeight, indicator_of_notMem hxt, indicator_of_notMem hxs']
  · filter_upwards [Iio_mem_nhds hsx] with t ht
    have hxt : x ∈ Ioi t := ht
    have hxs : x ∈ Ioi s := hsx
    simp only [cutoffWeight, indicator_of_mem hxt, indicator_of_mem hxs]

private theorem cutoffAiry_minor {k : ℕ} (t : ℝ) (z : Fin k → ℝ) :
    Fredholm.minor (cutoffAiry t) z =
      (univ.pi fun _ : Fin k => Ioi t).indicator (Fredholm.minor airyGramKernel) z := by
  by_cases hz : ∀ i, z i ∈ Ioi t
  · rw [indicator_of_mem (mem_univ_pi.mpr hz)]
    unfold Fredholm.minor
    congr 1
    ext i j
    simp only [Matrix.of_apply, cutoffAiry, cutoffWeight, indicator_of_mem (hz i),
      indicator_of_mem (hz j), one_mul]
  · obtain ⟨i, hi⟩ := not_forall.mp hz
    rw [indicator_of_notMem (fun hz' => hz (mem_univ_pi.mp hz'))]
    unfold Fredholm.minor
    refine Matrix.det_eq_zero_of_row_eq_zero i fun j => ?_
    simp only [Matrix.of_apply, cutoffAiry, cutoffWeight, indicator_of_notMem hi, zero_mul]

private theorem cutoffAiry_det_eq {s₀ t : ℝ} (ht : s₀ ≤ t)
    (K : Fredholm.Kernel ℝ (volume.restrict (Ioi s₀)))
    (hK : K.val = cutoffAiry t) :
    Fredholm.detOneSub K = tracyWidomGUE t := by
  change Fredholm.detOneSub K = Fredholm.detOneSub (airyFredholmKernel t)
  unfold Fredholm.detOneSub
  refine tsum_congr fun k => ?_
  cases k with
  | zero => rw [Fredholm.term_zero, Fredholm.term_zero]
  | succ k =>
      have hμ :
          (Fredholm.tupleMeasure (volume.restrict (Ioi s₀)) (k + 1)).restrict
              (univ.pi fun _ : Fin (k + 1) => Ioi t) =
            Fredholm.tupleMeasure (volume.restrict (Ioi t)) (k + 1) := by
        unfold Fredholm.tupleMeasure
        rw [Measure.restrict_pi_pi, Measure.restrict_restrict_of_subset (Ioi_subset_Ioi ht)]
      unfold Fredholm.term
      rw [hK]
      simp_rw [cutoffAiry_minor]
      rw [integral_indicator (MeasurableSet.univ_pi fun _ => measurableSet_Ioi), hμ]
      rfl

theorem continuous_tracyWidomGUE : Continuous tracyWidomGUE := by
  refine continuous_iff_continuousAt.mpr fun s => ?_
  obtain ⟨s₀, hs₀⟩ := exists_lt s
  obtain ⟨C, hC, hbound⟩ := norm_airyGramKernel_le_exp
  let a : ℝ → ℝ := fun x => C * Real.exp (-x)
  let b : ℝ → ℝ := fun x => Real.exp (-x)
  have ha (x : ℝ) : 0 ≤ a x := mul_nonneg hC.le (Real.exp_pos _).le
  have hb (x : ℝ) : 0 ≤ b x := (Real.exp_pos _).le
  have hab : Integrable (fun x => a x * b x) (volume.restrict (Ioi s₀)) := by
    have hexp : IntegrableOn (fun x : ℝ => C * Real.exp (-2 * x)) (Ioi s₀) :=
      (integrableOn_exp_mul_Ioi (a := -2) (by norm_num) s₀).const_mul C
    have hweight (x : ℝ) : a x * b x = C * Real.exp (-2 * x) := by
      change C * Real.exp (-x) * Real.exp (-x) = _
      rw [mul_assoc, ← Real.exp_add, show -x + -x = -2 * x by ring]
    simpa only [hweight, IntegrableOn] using hexp
  let K (t : ℝ) : Fredholm.Kernel ℝ (volume.restrict (Ioi s₀)) :=
    ⟨cutoffAiry t, Fredholm.isAdmissible_of_bound
      (cutoffAiry_stronglyMeasurable t) ha hb hab (cutoffAiry_bound hC.le hbound t)⟩
  have hconull : ∀ᵐ x ∂volume.restrict (Ioi s₀), x ∈ Ioi s₀ \ {s} := by
    have hne : ∀ᵐ x ∂volume.restrict (Ioi s₀), x ≠ s :=
      Measure.ae_ne _ _
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi, hne] with x hx hxs
    exact ⟨hx, hxs⟩
  have hlim : Tendsto (fun t => Fredholm.detOneSub (K t)) (𝓝 s)
      (𝓝 (Fredholm.detOneSub (K s))) := by
    refine Fredholm.tendsto_detOneSub_of_bound ha hb hab
      (Eventually.of_forall (cutoffAiry_bound hC.le hbound)) hconull ?_
    intro x hx y hy
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [cutoffWeight_eventually_eq (show x ≠ s from hx.2),
      cutoffWeight_eventually_eq (show y ≠ s from hy.2)] with t hxt hyt
    change cutoffAiry s x y = cutoffAiry t x y
    rw [cutoffAiry, cutoffAiry, hxt, hyt]
  rw [cutoffAiry_det_eq hs₀.le (K s) rfl] at hlim
  refine hlim.congr' ?_
  filter_upwards [Ioi_mem_nhds hs₀] with t ht
  exact cutoffAiry_det_eq (le_of_lt ht) (K t) rfl

end KPZDirectedLandscape.Airy
