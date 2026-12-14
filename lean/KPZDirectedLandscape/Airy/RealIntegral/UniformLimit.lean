module

public import KPZDirectedLandscape.Airy.RealIntegral.FiniteCosine
public import KPZDirectedLandscape.Airy.Vertical.Ai
public import Mathlib.Topology.UniformSpace.UniformConvergence
import KPZDirectedLandscape.Airy.RealIntegral.ImaginaryConnectors
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.MetricSpace.Pseudo.Basic

/-!
# Compact-uniform convergence of the real Airy cutoff

A single Gaussian controls the tails on the unit line for all bounded real
arguments. Together with the horizontal integral estimates, this gives the
real oscillatory representation as a compact-uniform limit.
-/

public section

open Filter MeasureTheory Set
open scoped BigOperators ENNReal Topology

namespace KPZDirectedLandscape.Airy

private noncomputable def airyUnitGaussian (M t : ℝ) : ℝ :=
  (Real.exp (1 / 3 + M) / (2 * Real.pi)) * Real.exp (-(t ^ 2))

private theorem airy_unit_gaussian_nonneg (M t : ℝ) : 0 ≤ airyUnitGaussian M t := by
  unfold airyUnitGaussian
  positivity

private theorem integrable_airyUnitGaussian (M : ℝ) :
    Integrable (airyUnitGaussian M) volume := by
  unfold airyUnitGaussian
  simpa only [neg_one_mul] using
    (integrable_exp_neg_mul_sq (b := 1) zero_lt_one).const_mul
      (Real.exp (1 / 3 + M) / (2 * Real.pi))

private theorem norm_airy_unit_integrand_le {M x : ℝ} (hx : |x| ≤ M) (t : ℝ) :
    ‖airyVerticalIntegrand ⟨1, zero_lt_one⟩ x t‖ ≤ airyUnitGaussian M t := by
  unfold airyVerticalIntegrand airyUnitGaussian
  rw [norm_div, Complex.norm_exp, airy_vertical_exponent_re]
  simp only [one_pow, one_mul]
  have hden : 2 * (Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) := by push_cast; rfl
  rw [hden, Complex.norm_real, Real.norm_of_nonneg Real.two_pi_pos.le, ← mul_div_right_comm,
    ← Real.exp_add]
  refine div_le_div_of_nonneg_right (Real.exp_le_exp.mpr ?_) Real.two_pi_pos.le
  linarith only [(neg_le_abs x).trans hx]

private theorem norm_airy_unit_tail_le {M x R : ℝ} (hx : |x| ≤ M) (hR : 0 ≤ R) :
    ‖(airyAi x : ℂ) - (∫ t in -R..R, airyVerticalIntegrand ⟨1, zero_lt_one⟩ x t)‖ ≤
      ∫ t in (Ioc (-R) R)ᶜ, airyUnitGaussian M t := by
  rw [← airyAi_vertical ⟨1, zero_lt_one⟩ x, intervalIntegral.integral_of_le (by linarith),
    ← setIntegral_compl measurableSet_Ioc (integrable_airyVerticalIntegrand ⟨1, zero_lt_one⟩ x)]
  exact norm_integral_le_of_norm_le (integrable_airyUnitGaussian M).integrableOn
    (Eventually.of_forall (norm_airy_unit_integrand_le hx))

private theorem tendsto_airy_unit_gaussian_tail (M : ℝ) :
    Tendsto (fun R : ℝ ↦ ∫ t in (Ioc (-R) R)ᶜ, airyUnitGaussian M t) atTop (𝓝 0) := by
  let g := airyUnitGaussian M
  have hg := integrable_airyUnitGaussian M
  have hlim :
      Tendsto (fun R : ℝ ↦ ∫ t, ((Ioc (-R) R)ᶜ).indicator g t)
        atTop (𝓝 (∫ _ : ℝ, (0 : ℝ))) := by
    refine tendsto_integral_filter_of_dominated_convergence g
      (Eventually.of_forall fun _ ↦ hg.aestronglyMeasurable.indicator measurableSet_Ioc.compl)
      (Eventually.of_forall fun R ↦ Eventually.of_forall fun t ↦ ?_) hg
      (Eventually.of_forall fun t ↦ ?_)
    · by_cases ht : t ∈ (Ioc (-R) R)ᶜ
      · rw [indicator_of_mem ht, Real.norm_of_nonneg (airy_unit_gaussian_nonneg M t)]
      · rw [indicator_of_notMem ht, norm_zero]
        exact airy_unit_gaussian_nonneg M t
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_gt_atTop (max (-t) t)] with R hR
      have ht : t ∈ Ioc (-R) R :=
        ⟨by linarith only [(le_max_left (-t) t).trans_lt hR],
          ((le_max_right (-t) t).trans_lt hR).le⟩
      exact (indicator_of_notMem (notMem_compl_iff.mpr ht) g).symm
  simpa only [integral_zero, integral_indicator measurableSet_Ioc.compl] using hlim

private theorem tendsto_airy_connector_rate (M : ℝ) :
    Tendsto (fun R : ℝ ↦ R ^ 2 - M - 1 / 3) atTop atTop := by
  refine tendsto_atTop.2 fun b ↦ ?_
  have hsq : Tendsto (fun R : ℝ ↦ R ^ 2) atTop atTop := tendsto_pow_atTop two_ne_zero
  filter_upwards [hsq.eventually_ge_atTop (b + M + 1 / 3)] with R hR
  linarith only [hR]

/-- The real Airy cosine cutoffs converge uniformly on each compact set of arguments. -/
theorem tendstoUniformlyOn_airyAiTruncated {S : Set ℝ} (hS : IsCompact S) :
    TendstoUniformlyOn airyAiTruncated airyAi atTop S := by
  obtain ⟨M, hM⟩ := hS.isBounded.exists_norm_le
  have hk := tendsto_airy_connector_rate M
  have hconnector : Tendsto (fun R : ℝ ↦ 2 * ((R ^ 2 - M - 1 / 3)⁻¹ / (2 * Real.pi)))
      atTop (𝓝 0) := by
    simpa only [Function.comp_apply, zero_div, mul_zero] using
      ((tendsto_inv_atTop_zero.comp hk).div_const (2 * Real.pi)).const_mul 2
  have hsum := (tendsto_airy_unit_gaussian_tail M).add hconnector
  rw [add_zero] at hsum
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε ↦ ?_
  filter_upwards [hsum (gt_mem_nhds hε), eventually_ge_atTop (0 : ℝ),
    hk.eventually_gt_atTop 0] with R herr hR hkR
  intro x hx
  have hxM : |x| ≤ M := by simpa only [Real.norm_eq_abs] using hM x hx
  let z := ∫ t in -R..R, airyVerticalIntegrand ⟨1, zero_lt_one⟩ x t
  have htail := norm_airy_unit_tail_le hxM hR
  have hcut := norm_airy_unit_cutoff_sub_truncated_le hxM hkR
  calc
    dist (airyAi x) (airyAiTruncated R x) = dist (airyAi x : ℂ) (airyAiTruncated R x : ℂ) := by
      rw [dist_eq_norm, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real]
    _ ≤ dist (airyAi x : ℂ) z + dist z (airyAiTruncated R x : ℂ) := dist_triangle _ _ _
    _ ≤ (∫ t in (Ioc (-R) R)ᶜ, airyUnitGaussian M t) +
        2 * ((R ^ 2 - M - 1 / 3)⁻¹ / (2 * Real.pi)) := by
      rw [dist_eq_norm, dist_eq_norm]
      exact add_le_add htail hcut
    _ < ε := herr

end KPZDirectedLandscape.Airy
