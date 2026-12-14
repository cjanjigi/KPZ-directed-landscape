module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Topology.MetricSpace.Polish

import KPZDirectedLandscape.FieldProbability.Weak.Prokhorov
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Portmanteau

/-!
# Weak convergence under changing readouts

The error in a bounded Lipschitz test is small uniformly on a compact containment
set, and the complementary mass is uniformly small by tightness.
-/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace KPZDirectedLandscape.FieldProbability

private theorem integral_readout_map
    {X Y : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    (ρ : ProbabilityMeasure X) (c : C(X, Y)) {f : Y → ℝ} (hf : Continuous f) :
    (∫ y, f y ∂(ρ.map c : ProbabilityMeasure Y)) = ∫ x, f (c x) ∂ρ := by
  rw [ProbabilityMeasure.toMeasure_map]
  exact integral_map c.continuous.measurable.aemeasurable
    hf.measurable.aestronglyMeasurable

private theorem norm_integral_readout_le
    {X : Type*} [MeasurableSpace X] (ρ : ProbabilityMeasure X) {g : X → ℝ}
    (hg : Integrable g ρ) {K : Set X} (hK : MeasurableSet K) {q B : ℝ}
    (hq : 0 ≤ q) (hB : 0 ≤ B) (hsmall : ∀ x ∈ K, ‖g x‖ ≤ q)
    (hbound : ∀ x, ‖g x‖ ≤ B) (htail : (ρ : Measure X).real Kᶜ ≤ q / (B + 1)) :
    ‖∫ x, g x ∂ρ‖ ≤ q + q := by
  have hins : ‖∫ x in K, g x ∂ρ‖ ≤ q := by
    calc
      _ ≤ q * (ρ : Measure X).real K := by
        rw [← measureReal_restrict_apply_univ]
        exact norm_integral_le_of_norm_le_const ((ae_restrict_mem hK).mono hsmall)
      _ ≤ q * 1 := by
        apply mul_le_mul_of_nonneg_left _ hq
        calc
          _ ≤ (ρ : Measure X).real univ := measureReal_mono (subset_univ K)
          _ = 1 := by simp
      _ = q := mul_one q
  have hout : ‖∫ x in Kᶜ, g x ∂ρ‖ ≤ q := by
    calc
      _ ≤ B * (ρ : Measure X).real Kᶜ := by
        rw [← measureReal_restrict_apply_univ]
        exact norm_integral_le_of_norm_le_const (ae_of_all _ hbound)
      _ ≤ B * (q / (B + 1)) := mul_le_mul_of_nonneg_left htail hB
      _ ≤ (B + 1) * (q / (B + 1)) :=
        mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
          (div_nonneg hq (by positivity))
      _ = q := mul_div_cancel₀ _ (by positivity)
  rw [← integral_add_compl hK hg]
  exact (norm_add_le _ _).trans (add_le_add hins hout)

private theorem integral_readout_error_tendsto
    {X Y : Type*} [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    [MetricSpace Y] {μ : ℕ → ProbabilityMeasure X}
    (htight : IsTightMeasureSet (range fun n => (μ n : Measure X)))
    (a : ℕ → C(X, Y)) (b : C(X, Y))
    (hab : ∀ K : Set X, IsCompact K → TendstoUniformlyOn (fun n x => a n x) b atTop K)
    {f : Y → ℝ} {L : NNReal} (hf : LipschitzWith L f) {B : ℝ} (hB : 0 ≤ B)
    (hbound : ∀ y, ‖f y‖ ≤ B) :
    Tendsto (fun n => ∫ x, (f (a n x) - f (b x)) ∂(μ n)) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  let q := ε / 3
  have hq : 0 < q := by dsimp [q]; positivity
  have hδ : 0 < q / (2 * B + 1) := by positivity
  obtain ⟨K, hK, htail⟩ :=
    isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp htight
      (ENNReal.ofReal (q / (2 * B + 1))) (ENNReal.ofReal_pos.mpr hδ)
  have hL : 0 < (L : ℝ) + 1 := by positivity
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp (hab K hK)
    (q / ((L : ℝ) + 1)) (div_pos hq hL)] with n hn
  have hsmall (x : X) (hx : x ∈ K) : ‖f (a n x) - f (b x)‖ ≤ q := by
    rw [← dist_eq_norm, dist_comm (f (a n x))]
    calc
      _ ≤ (L : ℝ) * dist (b x) (a n x) := hf.dist_le_mul _ _
      _ ≤ ((L : ℝ) + 1) * dist (b x) (a n x) :=
        mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) dist_nonneg
      _ ≤ ((L : ℝ) + 1) * (q / ((L : ℝ) + 1)) :=
        mul_le_mul_of_nonneg_left (hn x hx).le hL.le
      _ = q := mul_div_cancel₀ _ hL.ne'
  have hg (x : X) : ‖f (a n x) - f (b x)‖ ≤ 2 * B :=
    (norm_sub_le _ _).trans (by linarith only [hbound (a n x), hbound (b x)])
  have hcont : Continuous fun x => f (a n x) - f (b x) :=
    (hf.continuous.comp (a n).continuous).sub (hf.continuous.comp b.continuous)
  have hi : Integrable (fun x => f (a n x) - f (b x)) (μ n) :=
    (integrable_const (2 * B)).mono' hcont.measurable.aestronglyMeasurable (ae_of_all _ hg)
  have hreal : (μ n : Measure X).real Kᶜ ≤ q / (2 * B + 1) := by
    rw [measureReal_def, ← ENNReal.toReal_ofReal hδ.le]
    exact ENNReal.toReal_mono ENNReal.ofReal_ne_top (htail _ (mem_range_self n))
  rw [dist_zero_right]
  exact (norm_integral_readout_le (μ n) hi hK.isClosed.measurableSet
    hq.le (by positivity) hsmall hg hreal).trans_lt (by dsimp [q]; linarith only [hε])

/-- Continuous readouts converging uniformly on compact sets preserve weak limits
of weakly convergent sequences on Polish spaces, including moving evaluations. -/
theorem tendsto_map_of_locallyUniformly_tendsto {X Y : Type*} [TopologicalSpace X]
    [PolishSpace X] [MeasurableSpace X] [BorelSpace X] [MetricSpace Y]
    [MeasurableSpace Y] [BorelSpace Y]
    {μ : ℕ → ProbabilityMeasure X} {ν : ProbabilityMeasure X}
    (hμ : Tendsto μ atTop (𝓝 ν)) (a : ℕ → C(X, Y)) (b : C(X, Y))
    (hab : ∀ K : Set X, IsCompact K → TendstoUniformlyOn (fun n x => a n x) b atTop K) :
    Tendsto (fun n => (μ n).map (a n)) atTop (𝓝 (ν.map b)) := by
  have hcompact := hμ.isCompact_insert_range
  have hclosure : IsCompact (closure (range μ)) :=
    hcompact.of_isClosed_subset isClosed_closure
      (closure_minimal (subset_insert ν (range μ)) hcompact.isClosed)
  have htight : IsTightMeasureSet (range fun n => (μ n : Measure X)) := by
    change IsTightMeasureSet (range ((fun ρ : ProbabilityMeasure X => (ρ : Measure X)) ∘ μ))
    rw [range_comp]
    exact (isTightMeasureSet_iff_isCompact_probabilityClosure (range μ)).mpr hclosure
  apply tendsto_iff_forall_lipschitz_integral_tendsto.mpr
  intro f hbounded hlip
  obtain ⟨C, hC⟩ := hbounded
  obtain ⟨L, hL⟩ := hlip
  obtain ⟨x₀⟩ := ν.nonempty
  let y₀ := b x₀
  let B := C + ‖f y₀‖
  have hB : 0 ≤ B := add_nonneg ((dist_nonneg (x := f y₀) (y := f y₀)).trans (hC y₀ y₀))
    (norm_nonneg _)
  have hbound (y : Y) : ‖f y‖ ≤ B := by
    have hdiff : ‖f y - f y₀‖ ≤ C := by
      rw [← dist_eq_norm]
      exact hC y y₀
    calc
      ‖f y‖ = ‖(f y - f y₀) + f y₀‖ := by rw [sub_add_cancel]
      _ ≤ ‖f y - f y₀‖ + ‖f y₀‖ := norm_add_le _ _
      _ ≤ B := add_le_add hdiff le_rfl
  have hfixed := tendsto_iff_forall_lipschitz_integral_tendsto.mp
    (ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous μ ν hμ b.continuous)
    f ⟨C, hC⟩ ⟨L, hL⟩
  simp only [integral_readout_map _ _ hL.continuous] at hfixed ⊢
  have herror := integral_readout_error_tendsto htight a b hab hL hB hbound
  have hint (ρ : ProbabilityMeasure X) (c : C(X, Y)) :
      Integrable (fun x => f (c x)) ρ :=
    (integrable_const B).mono' (hL.continuous.comp c.continuous).measurable.aestronglyMeasurable
      (ae_of_all _ fun x => hbound (c x))
  simp only [integral_sub (hint (μ _) (a _)) (hint (μ _) b)] at herror
  simpa only [Pi.add_apply, sub_add_cancel, zero_add] using herror.add hfixed

/-- Evaluations at converging locations preserve weak convergence of field laws. -/
theorem tendsto_map_field_eval_moving {X Y : Type*} [TopologicalSpace X]
    [LocallyCompactSpace X] [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    [PolishSpace C(X, Y)] [MeasurableSpace C(X, Y)] [BorelSpace C(X, Y)]
    {μ : ℕ → ProbabilityMeasure C(X, Y)} {ν : ProbabilityMeasure C(X, Y)}
    (hμ : Tendsto μ atTop (𝓝 ν)) {z : ℕ → X} {p : X}
    (hz : Tendsto z atTop (𝓝 p)) :
    Tendsto (fun n => (μ n).map (fun f => f (z n))) atTop (𝓝 (ν.map (fun f => f p))) := by
  let ev (x : X) : C(C(X, Y), Y) := ⟨fun f => f x, continuous_eval_const x⟩
  apply tendsto_map_of_locallyUniformly_tendsto hμ (fun n => ev (z n)) (ev p)
  intro K hK
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have hdist : Continuous fun xf : X × C(X, Y) => dist (xf.2 p) (xf.2 xf.1) :=
    ((continuous_eval_const p).comp continuous_snd).dist
      (continuous_eval.comp (continuous_snd.prodMk continuous_fst))
  change ∀ᶠ n in atTop, ∀ f ∈ K, dist (f p) (f (z n)) < ε
  refine hz.eventually (p := fun x => ∀ f ∈ K, dist (f p) (f x) < ε) ?_
  apply hK.eventually_forall_of_forall_eventually
  intro f _hf
  exact hdist.continuousAt.eventually_lt continuousAt_const (by simpa only [dist_self] using hε)

end KPZDirectedLandscape.FieldProbability
