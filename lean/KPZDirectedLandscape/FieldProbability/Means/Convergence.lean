module

public import KPZDirectedLandscape.FieldProbability.Means.Tails
import KPZDirectedLandscape.FieldProbability.Means.Clipping
import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Convergence of means under uniform integrability

A signed clip is a weak test. The uniform tail bound controls its error under all
input laws, and dominated convergence controls its error under the limit law.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace KPZDirectedLandscape.FieldProbability

variable {X : Type*} [TopologicalSpace X]

private theorem signedClip_apply (g : C(X, ℝ)) (m : ℕ) (x : X) :
    meansSignedClip g m x = max (-(m : ℝ)) (min (m : ℝ) (g x)) := rfl

private theorem signedClip_eq_of_abs_le (g : C(X, ℝ)) {m : ℕ} {x : X} (hx : |g x| ≤ m) :
    meansSignedClip g m x = g x := by
  obtain ⟨hl, hu⟩ := abs_le.mp hx
  rw [signedClip_apply, min_eq_right hu, max_eq_right hl]

private theorem norm_signedClip_le_abs (g : C(X, ℝ)) (m : ℕ) (x : X) :
    ‖meansSignedClip g m x‖ ≤ |g x| := by
  have hm : 0 ≤ (m : ℝ) := Nat.cast_nonneg _
  rw [Real.norm_eq_abs, signedClip_apply, abs_le]
  exact ⟨le_max_of_le_right (le_min ((neg_nonpos.mpr (abs_nonneg _)).trans hm) (neg_abs_le _)),
    max_le ((neg_nonpos.mpr hm).trans (abs_nonneg _)) ((min_le_right _ _).trans (le_abs_self _))⟩

private theorem norm_sub_signedClip_le_tail (g : C(X, ℝ)) (m : ℕ) (x : X) :
    ‖g x - meansSignedClip g m x‖ ≤ {x | (m : ℝ) < |g x|}.indicator (fun x => |g x|) x := by
  by_cases hx : (m : ℝ) < |g x|
  · rw [indicator_of_mem (show x ∈ {x | (m : ℝ) < |g x|} from hx), Real.norm_eq_abs,
      signedClip_apply]
    have hm : 0 ≤ (m : ℝ) := Nat.cast_nonneg _
    by_cases hhi : (m : ℝ) ≤ g x
    · rw [min_eq_left hhi, max_eq_right ((neg_nonpos.mpr hm).trans hm),
        abs_of_nonneg (sub_nonneg.mpr hhi), abs_of_nonneg (hm.trans hhi)]
      exact sub_le_self _ hm
    · rw [min_eq_right (le_of_not_ge hhi)]
      by_cases hlo : g x ≤ -(m : ℝ)
      · rw [max_eq_left hlo, abs_of_nonpos (sub_nonpos.mpr hlo),
          abs_of_nonpos (hlo.trans (neg_nonpos.mpr hm))]
        linarith only [hm]
      · rw [max_eq_right (le_of_not_ge hlo), sub_self, abs_zero]
        exact abs_nonneg _
  · rw [indicator_of_notMem (show x ∉ {x | (m : ℝ) < |g x|} from hx),
      signedClip_eq_of_abs_le g (le_of_not_gt hx), sub_self, norm_zero]

variable [MeasurableSpace X] [BorelSpace X]

private theorem dist_integral_signedClip_le_tail (η : ProbabilityMeasure X) (g : C(X, ℝ))
    (hg : Integrable g (η : Measure X)) (m : ℕ) :
    dist (∫ x, g x ∂(η : Measure X)) (∫ x, meansSignedClip g m x ∂(η : Measure X)) ≤
      (∫⁻ x in {x | (m : ℝ) < |g x|}, ENNReal.ofReal |g x| ∂(η : Measure X)).toReal := by
  let s : Set X := {x | (m : ℝ) < |g x|}
  have hs : MeasurableSet s := measurableSet_lt measurable_const g.continuous.abs.measurable
  have hc : Integrable (meansSignedClip g m) (η : Measure X) :=
    (meansSignedClip g m).integrable (η : Measure X)
  have habs : Integrable (fun x => |g x|) (η : Measure X) := hg.abs
  rw [dist_eq_norm, ← integral_sub hg hc]
  calc
    ‖∫ x, (g x - meansSignedClip g m x) ∂(η : Measure X)‖ ≤
        ∫ x, ‖g x - meansSignedClip g m x‖ ∂(η : Measure X) := norm_integral_le_integral_norm _
    _ ≤ ∫ x, s.indicator (fun x => |g x|) x ∂(η : Measure X) :=
      integral_mono (hg.sub hc).norm (habs.indicator hs) (norm_sub_signedClip_le_tail g m)
    _ = _ := by
      rw [integral_indicator hs, integral_eq_lintegral_of_nonneg_ae
        (Eventually.of_forall fun x => abs_nonneg (g x)) habs.aestronglyMeasurable.restrict]

private theorem tendsto_integral_signedClip (η : ProbabilityMeasure X) (g : C(X, ℝ))
    (hg : Integrable g (η : Measure X)) :
    Tendsto (fun m => ∫ x, meansSignedClip g m x ∂(η : Measure X)) atTop
      (𝓝 (∫ x, g x ∂(η : Measure X))) := by
  refine tendsto_integral_of_dominated_convergence (fun x => |g x|)
    (fun m => (meansSignedClip g m).continuous.measurable.aestronglyMeasurable)
    hg.abs (fun m => Eventually.of_forall (norm_signedClip_le_abs g m)) ?_
  refine Eventually.of_forall fun x => ?_
  obtain ⟨k, hk⟩ := exists_nat_ge |g x|
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop k] with m hm
  exact (signedClip_eq_of_abs_le g (hk.trans (Nat.cast_le.mpr hm))).symm

/-- Uniform integrability and weak convergence give integrability under each law
and convergence of the genuine Bochner means of a continuous observable. -/
theorem tendsto_integral_of_tendsto_of_uniformlyIntegrableLaws {X : Type*}
    [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    {μ : ℕ → ProbabilityMeasure X} {ν : ProbabilityMeasure X}
    (hμ : Tendsto μ atTop (𝓝 ν)) (g : C(X, ℝ)) (hui : UniformlyIntegrableLaws μ g) :
    (∀ n, Integrable g (μ n : Measure X)) ∧ Integrable g (ν : Measure X) ∧
      Tendsto (fun n => ∫ x, g x ∂(μ n : Measure X)) atTop
        (𝓝 (∫ x, g x ∂(ν : Measure X))) := by
  obtain ⟨hinput, hlimit⟩ := means_integrable_of_tendsto hμ g hui
  refine ⟨hinput, hlimit, Metric.tendsto_atTop.2 fun ε hε => ?_⟩
  have hεthird : 0 < ε / 3 := div_pos hε (by norm_num)
  obtain ⟨R, _, hR⟩ := hui (ENNReal.ofReal (ε / 3)) (ENNReal.ofReal_pos.mpr hεthird)
  obtain ⟨k, hk⟩ := exists_nat_ge R
  obtain ⟨j, hj⟩ := Metric.tendsto_atTop.1 (tendsto_integral_signedClip ν g hlimit)
    (ε / 3) hεthird
  let m := max k j
  have hRle : R ≤ (m : ℝ) := hk.trans (Nat.cast_le.mpr (le_max_left _ _))
  have huniform (n : ℕ) :
      dist (∫ x, g x ∂(μ n : Measure X)) (∫ x, meansSignedClip g m x ∂(μ n : Measure X)) ≤
        ε / 3 := by
    refine (dist_integral_signedClip_le_tail (μ n) g (hinput n) m).trans ?_
    have htail :
        ∫⁻ x in {x | (m : ℝ) < |g x|}, ENNReal.ofReal |g x| ∂(μ n : Measure X) ≤
          ENNReal.ofReal (ε / 3) :=
      (lintegral_mono_set fun _ hx => hRle.trans_lt hx).trans (hR n)
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top htail).trans_eq
      (ENNReal.toReal_ofReal hεthird.le)
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1
    (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hμ (meansSignedClip g m))
    (ε / 3) hεthird
  refine ⟨N, fun n hn => ?_⟩
  let a := ∫ x, g x ∂(μ n : Measure X)
  let b := ∫ x, meansSignedClip g m x ∂(μ n : Measure X)
  let c := ∫ x, meansSignedClip g m x ∂(ν : Measure X)
  let d := ∫ x, g x ∂(ν : Measure X)
  change dist a d < ε
  have hab : dist a b ≤ ε / 3 := huniform n
  have hbc : dist b c < ε / 3 := hN n hn
  have hcd : dist c d < ε / 3 := hj m (le_max_right _ _)
  have htriangle : dist a d ≤ dist a b + (dist b c + dist c d) :=
    (dist_triangle a b d).trans (add_le_add le_rfl (dist_triangle b c d))
  linarith only [htriangle, hab, hbc, hcd]

end KPZDirectedLandscape.FieldProbability
