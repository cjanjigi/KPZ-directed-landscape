module

public import KPZDirectedLandscape.Airy.Unitary.Isometry
public import KPZDirectedLandscape.Airy.Vertical.Ai
import KPZDirectedLandscape.Airy.KernelTransform.FrequencyCutoff
import KPZDirectedLandscape.Airy.RealIntegral.UniformLimit
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# The integral kernel of the L² Airy transform

The frequency cutoffs converge in L², and their kernels converge uniformly
on compact argument sets. On compactly supported input, an a.e. convergent
subsequence identifies the two limits. This gives the full-line kernel
`Ai(x + y)` of the operator in Tracy–Widom, §IV.B, p. 171, Lemma 2.
-/

public section

open Filter MeasureTheory Set
open scoped BigOperators ENNReal Topology

namespace KPZDirectedLandscape.Airy

private theorem tendsto_airy_cutoff_toLp {g : ℝ → ℂ} (hg : MemLp g 2 volume) :
    Tendsto (fun n : ℕ =>
      (hg.indicator (s := Icc (-(n : ℝ)) (n : ℝ)) measurableSet_Icc).toLp _)
      atTop (𝓝 (hg.toLp g)) := by
  let gN (n : ℕ) := (Icc (-(n : ℝ)) (n : ℝ)).indicator g
  have hm (n : ℕ) : MemLp (gN n) 2 volume := hg.indicator measurableSet_Icc
  change Tendsto (fun n => (hm n).toLp (gN n)) atTop (𝓝 (hg.toLp g))
  have hgN (x : ℝ) : ∀ᶠ n in atTop, gN n x = g x := by
    obtain ⟨N, hN⟩ := exists_nat_ge |x|
    filter_upwards [eventually_ge_atTop N] with n hn
    have hx : |x| ≤ (n : ℝ) := hN.trans (Nat.cast_le.mpr hn)
    exact indicator_of_mem (by simpa only [mem_Icc, abs_le] using hx) _
  have hsq :
      Tendsto (fun n => ∫ x, ‖gN n x - g x‖ ^ 2) atTop (𝓝 0) := by
    simpa only [integral_zero] using
      (tendsto_integral_filter_of_dominated_convergence (μ := volume)
        (F := fun n x => ‖gN n x - g x‖ ^ 2) (f := fun _ => (0 : ℝ))
        (fun x => ‖g x‖ ^ 2)
        (Eventually.of_forall fun n => ((hm n).aestronglyMeasurable.sub
          hg.aestronglyMeasurable).norm.pow 2)
        (Eventually.of_forall fun n => ae_of_all _ fun x => by
          by_cases hx : x ∈ Icc (-(n : ℝ)) (n : ℝ)
          · simp [gN, hx]
          · simp [gN, hx])
        (hg.integrable_norm_pow (p := 2) (by decide))
        (ae_of_all _ fun x => by
          refine tendsto_const_nhds.congr' ?_
          filter_upwards [hgN x] with n hn
          simp [hn]))
  rw [tendsto_iff_dist_tendsto_zero]
  have hdist (n : ℕ) :
      dist ((hm n).toLp (gN n)) (hg.toLp g) =
        (∫ x, ‖gN n x - g x‖ ^ 2) ^ ((2 : ℝ)⁻¹) := by
    rw [dist_eq_norm, ← MemLp.toLp_sub, Lp.norm_toLp, toReal_eLpNorm,
      lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by simp)
        ((hm n).sub hg).aestronglyMeasurable]
    norm_num [Real.rpow_natCast, Pi.sub_apply]
  simp_rw [hdist]
  have hl : Tendsto (fun n => (∫ x, ‖gN n x - g x‖ ^ 2) ^ ((2 : ℝ)⁻¹))
      atTop (𝓝 ((0 : ℝ) ^ ((2 : ℝ)⁻¹))) :=
    ((Real.continuous_rpow_const (by positivity : 0 ≤ (2 : ℝ)⁻¹)).tendsto 0).comp hsq
  rwa [Real.zero_rpow (by norm_num : (2 : ℝ)⁻¹ ≠ 0)] at hl

private theorem continuous_airy_cutoff_argument (R : ℝ) : Continuous (airyAiTruncated R) := by
  unfold airyAiTruncated
  exact (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun x t : ℝ => Real.cos (t ^ 3 / 3 + x * t)) (by fun_prop) 0 R).div_const _

private theorem tendstoUniformlyOn_airy_cutoff_integrals {f : ℝ → ℂ}
    (hf : MemLp f 2 volume) (hc : HasCompactSupport f)
    {K : Set ℝ} (hK : IsCompact K) :
    TendstoUniformlyOn
      (fun (n : ℕ) x => ∫ y, (airyAiTruncated (2 * Real.pi * (n : ℝ)) (x + y) : ℂ) * f y)
      (fun x => ∫ y, (airyAi (x + y) : ℂ) * f y) atTop K := by
  have h₁ := integrable_airy_compact_input hf hc
  let S := (fun z : ℝ × ℝ => z.1 + z.2) '' (K ×ˢ tsupport f)
  have hS : IsCompact S := (hK.prod hc).image (continuous_fst.add continuous_snd)
  have hscale : Tendsto (fun n : ℕ => 2 * Real.pi * (n : ℝ)) atTop atTop :=
    (tendsto_const_mul_atTop_of_pos (mul_pos (by norm_num) Real.pi_pos)).mpr
      tendsto_natCast_atTop_atTop
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
  let M := ∫ y, ‖f y‖
  have hM : 0 ≤ M := integral_nonneg fun _ => norm_nonneg _
  let δ := ε / (M + 1)
  have hδ : 0 < δ := div_pos hε (by linarith)
  have hUnif := Metric.tendstoUniformlyOn_iff.mp (tendstoUniformlyOn_airyAiTruncated hS) δ hδ
  filter_upwards [hscale.eventually hUnif] with n hn x hx
  let a : ℝ → ℂ := fun y => (airyAi (x + y) : ℂ) * f y
  let b : ℝ → ℂ := fun y => (airyAiTruncated (2 * Real.pi * (n : ℝ)) (x + y) : ℂ) * f y
  have ha : Integrable a := integrable_airyAi_mul_of_hasCompactSupport hf hc x
  have hb : Integrable b := integrable_mul_airy_compact_input h₁ hc
    (Complex.continuous_ofReal.comp ((continuous_airy_cutoff_argument _).comp
      (continuous_const.add continuous_id)))
  change dist (∫ y, a y) (∫ y, b y) < ε
  rw [dist_eq_norm, ← integral_sub ha hb]
  calc
    ‖∫ y, (a - b) y‖ ≤ ∫ y, ‖(a - b) y‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ y, δ * ‖f y‖ := by
      apply integral_mono (ha.sub hb).norm (h₁.norm.const_mul δ)
      intro y
      by_cases hy : y ∈ tsupport f
      · have hz : x + y ∈ S := mem_image_of_mem _ (show (x, y) ∈ K ×ˢ tsupport f from ⟨hx, hy⟩)
        have hdist := (hn (x + y) hz).le
        rw [Real.dist_eq] at hdist
        dsimp only [Pi.sub_apply, a, b]
        rw [← sub_mul, norm_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right hdist (norm_nonneg _)
      · have hzero : f y = 0 := by
          by_contra hs
          exact hy (subset_tsupport f hs)
        simp [a, b, hzero]
    _ = δ * M := integral_const_mul _ _
    _ < ε := by
      have hδM : δ * (M + 1) = ε := div_mul_cancel₀ _ (by positivity)
      linarith

theorem airyTransform_ae_eq_integral {f : ℝ → ℂ} (hf : MemLp f 2 volume)
    (hc : HasCompactSupport f) :
    ⇑(airyTransform (hf.toLp f)) =ᵐ[volume]
      fun x => ∫ y, (airyAi (x + y) : ℂ) * f y := by
  have h₁ := integrable_airy_compact_input hf hc
  let F := Lp.fourierTransformₗᵢ ℝ ℂ
  let A (n : ℕ) := F.symm ((memLp_airyFrequencyCutoff h₁ hf (n : ℝ)).toLp _)
  have hA : Tendsto A atTop (𝓝 (airyTransform (hf.toLp f))) := by
    rw [airyTransform_eq_inverse_airyFourierInput h₁ hf]
    exact (F.symm.continuous.tendsto _).comp
      (tendsto_airy_cutoff_toLp (memLp_airyFourierInput h₁ hf))
  obtain ⟨s, hs, hlim⟩ := (tendstoInMeasure_of_tendsto_Lp hA).exists_seq_tendsto_ae
  have hcut : ∀ᵐ x ∂volume, ∀ n : ℕ,
      A n x = ∫ y, (airyAiTruncated (2 * Real.pi * (n : ℝ)) (x + y) : ℂ) * f y :=
    ae_all_iff.mpr fun n => inverse_airyFrequencyCutoff_ae_eq h₁ hf (Nat.cast_nonneg n)
  filter_upwards [hlim, hcut] with x hx hxeq
  have hpoint := ((tendstoUniformlyOn_airy_cutoff_integrals hf hc
    (isCompact_singleton (x := x))).tendsto_at (mem_singleton x)).comp hs.tendsto_atTop
  refine tendsto_nhds_unique hx (hpoint.congr ?_)
  intro n
  exact (hxeq (s n)).symm

end KPZDirectedLandscape.Airy
