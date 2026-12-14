module

public import KPZDirectedLandscape.Airy.Gram.ProductL2
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-!
Tensor products of square-integrable inputs and continuity estimates for the
Airy Gram form on a restricted half-line.
-/

public section

namespace KPZDirectedLandscape.Airy

open Filter MeasureTheory Set
open scoped BigOperators ENNReal Topology

theorem airyForm_norm_toLp_eq_sqrt {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    {μ : Measure α} {f : α → E} (hf : MemLp f 2 μ) :
    ‖hf.toLp f‖ = Real.sqrt (∫ x, ‖f x‖ ^ 2 ∂μ) := by
  rw [Lp.norm_toLp, toReal_eLpNorm,
    lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by simp) hf.aestronglyMeasurable,
    Real.sqrt_eq_rpow]
  norm_num [Real.rpow_natCast]

theorem airyForm_sq_norm_toLp {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    {μ : Measure α} {f : α → E} (hf : MemLp f 2 μ) :
    ‖hf.toLp f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂μ := by
  rw [airyForm_norm_toLp_eq_sqrt hf, Real.sq_sqrt (integral_nonneg fun x => sq_nonneg ‖f x‖)]

theorem airyForm_integral_norm_mul_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    (∫ x, ‖f x‖ * ‖g x‖ ∂μ) ≤ ‖hf.toLp f‖ * ‖hg.toLp g‖ := by
  have hf' : MemLp f (ENNReal.ofReal 2) μ := by simpa using hf
  have hg' : MemLp g (ENNReal.ofReal 2) μ := by simpa using hg
  rw [airyForm_norm_toLp_eq_sqrt hf, airyForm_norm_toLp_eq_sqrt hg]
  simpa [Real.sqrt_eq_rpow, Real.rpow_natCast] using
    integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two hf' hg'

private theorem memLp_airyForm_tensor {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [SFinite μ] [SFinite ν]
    {f : α → ℝ} {g : β → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 ν) :
    MemLp (fun p : α × β => f p.1 * g p.2) 2 (μ.prod ν) := by
  apply (memLp_two_iff_integrable_sq (f := fun p : α × β => f p.1 * g p.2)
    ((hf.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).mul
      (hg.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd))).2
  simp only [mul_pow]
  exact ((memLp_two_iff_integrable_sq hf.aestronglyMeasurable).1 hf).mul_prod
    ((memLp_two_iff_integrable_sq hg.aestronglyMeasurable).1 hg)

private theorem norm_toLp_airyForm_tensor {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [SFinite μ] [SFinite ν]
    {f : α → ℝ} {g : β → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 ν) :
    ‖(memLp_airyForm_tensor hf hg).toLp (fun p : α × β => f p.1 * g p.2)‖ = ‖hf.toLp f‖ * ‖hg.toLp g‖ := by
  rw [airyForm_norm_toLp_eq_sqrt (memLp_airyForm_tensor hf hg),
    airyForm_norm_toLp_eq_sqrt hf, airyForm_norm_toLp_eq_sqrt hg]
  simp_rw [norm_mul, mul_pow]
  rw [integral_prod_mul (fun x => ‖f x‖ ^ 2) (fun y => ‖g y‖ ^ 2),
    Real.sqrt_mul (integral_nonneg fun x => sq_nonneg ‖f x‖)]

theorem airyForm_integrable_pair (s : ℝ) {f g : ℝ → ℝ}
    (hf : MemLp f 2 (volume.restrict (Ioi s))) (hg : MemLp g 2 (volume.restrict (Ioi s))) :
    Integrable (fun p : ℝ × ℝ => f p.1 * airyGramKernel p.1 p.2 * g p.2)
      ((volume.restrict (Ioi s)).prod (volume.restrict (Ioi s))) := by
  convert (memLp_airyForm_tensor hf hg).integrable_mul (memLp_airyGramKernel_prod s) using 1
  ext p
  exact mul_right_comm _ _ _

private theorem abs_airyForm_pair_le (s : ℝ) {f g : ℝ → ℝ}
    (hf : MemLp f 2 (volume.restrict (Ioi s))) (hg : MemLp g 2 (volume.restrict (Ioi s))) :
    let μ : Measure ℝ := volume.restrict (Ioi s)
    |∫ p : ℝ × ℝ, f p.1 * airyGramKernel p.1 p.2 * g p.2 ∂(μ.prod μ)| ≤
      ‖(memLp_airyGramKernel_prod s).toLp _‖ * (‖hf.toLp f‖ * ‖hg.toLp g‖) := by
  dsimp only
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  have h := airyForm_integral_norm_mul_le (memLp_airyGramKernel_prod s) (memLp_airyForm_tensor hf hg)
  rw [norm_toLp_airyForm_tensor hf hg] at h
  convert h using 1
  apply integral_congr_ae
  exact ae_of_all _ fun p => by
    change ‖f p.1 * airyGramKernel p.1 p.2 * g p.2‖ =
      ‖airyGramKernel p.1 p.2‖ * ‖f p.1 * g p.2‖
    simp only [norm_mul]
    ac_rfl

theorem airyForm_abs_sub_le (s : ℝ) {f g : ℝ → ℝ}
    (hf : MemLp f 2 (volume.restrict (Ioi s))) (hg : MemLp g 2 (volume.restrict (Ioi s))) :
    let μ : Measure ℝ := volume.restrict (Ioi s)
    let Q := fun h : ℝ → ℝ =>
      ∫ p : ℝ × ℝ, h p.1 * airyGramKernel p.1 p.2 * h p.2 ∂(μ.prod μ)
    |Q f - Q g| ≤ ‖(memLp_airyGramKernel_prod s).toLp _‖ *
      (‖hf.toLp f‖ + ‖hg.toLp g‖) * ‖(hf.sub hg).toLp (f - g)‖ := by
  dsimp only
  rw [← integral_sub (airyForm_integrable_pair s hf hf) (airyForm_integrable_pair s hg hg)]
  have heq : ∀ p : ℝ × ℝ,
      f p.1 * airyGramKernel p.1 p.2 * f p.2 -
        g p.1 * airyGramKernel p.1 p.2 * g p.2 =
      (f - g) p.1 * airyGramKernel p.1 p.2 * f p.2 +
        g p.1 * airyGramKernel p.1 p.2 * (f - g) p.2 := by
    intro p
    simp only [Pi.sub_apply]
    ring
  simp_rw [heq]
  rw [integral_add (airyForm_integrable_pair s (hf.sub hg) hf)
    (airyForm_integrable_pair s hg (hf.sub hg))]
  refine (abs_add_le ..).trans ((add_le_add (abs_airyForm_pair_le s (hf.sub hg) hf)
    (abs_airyForm_pair_le s hg (hf.sub hg))).trans_eq ?_)
  ring

end KPZDirectedLandscape.Airy
