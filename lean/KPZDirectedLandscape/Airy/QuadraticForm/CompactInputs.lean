module

public import KPZDirectedLandscape.Airy.QuadraticForm.ProductEstimates
public import KPZDirectedLandscape.Airy.Unitary.Isometry
import KPZDirectedLandscape.Airy.KernelTransform.KernelLimit
import KPZDirectedLandscape.Airy.Derivatives.Differentiate
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Integral.Prod

/-!
The half-line Airy factor on compactly supported inputs and absolute
integrability for the Gram kernel's three-variable Fubini calculation.
-/

public section

namespace KPZDirectedLandscape.Airy

open Filter MeasureTheory Set
open scoped BigOperators ENNReal Topology

theorem airyForm_memLp_zeroExtension (s : ℝ) {f : ℝ → ℝ}
    (hf : MemLp f 2 (volume.restrict (Ioi s))) :
    MemLp (fun x => Complex.ofReal ((Ioi s).indicator f x)) 2 volume :=
  ((memLp_indicator_iff_restrict measurableSet_Ioi).2 hf).ofReal

theorem airyForm_transform_zeroExtension (s : ℝ) {f : ℝ → ℝ}
    (hf : MemLp f 2 (volume.restrict (Ioi s))) (hc : HasCompactSupport f) :
    ⇑(airyTransform ((airyForm_memLp_zeroExtension s hf).toLp _)) =ᵐ[volume]
      fun u => Complex.ofReal (∫ x in Ioi s, f x * airyAi (x + u)) := by
  have hc' : HasCompactSupport (fun x => Complex.ofReal ((Ioi s).indicator f x)) := by
    apply hc.mono
    intro x hx
    by_contra hzero
    have hfzero : f x = 0 := by simpa only [Function.mem_support, not_not] using hzero
    by_cases hxs : x ∈ Ioi s
    · exact hx (by simp [indicator_of_mem hxs, hfzero])
    · exact hx (by simp [indicator_of_notMem hxs])
  filter_upwards [airyTransform_ae_eq_integral (airyForm_memLp_zeroExtension s hf) hc'] with u hu
  rw [hu, ← integral_complex_ofReal, ← integral_indicator measurableSet_Ioi]
  apply integral_congr_ae
  exact ae_of_all _ fun x => by
    by_cases hx : x ∈ Ioi s
    · simp [indicator_of_mem hx, add_comm u x, mul_comm]
    · simp [indicator_of_notMem hx]

theorem airyForm_sq_norm_zeroExtension (s : ℝ) {f : ℝ → ℝ}
    (hf : MemLp f 2 (volume.restrict (Ioi s))) :
    ‖(airyForm_memLp_zeroExtension s hf).toLp _‖ ^ 2 = ‖hf.toLp f‖ ^ 2 := by
  rw [airyForm_sq_norm_toLp (airyForm_memLp_zeroExtension s hf), airyForm_sq_norm_toLp hf,
    ← integral_indicator measurableSet_Ioi]
  apply integral_congr_ae
  exact ae_of_all _ fun x => by
    by_cases hx : x ∈ Ioi s
    · simp [indicator_of_mem hx]
    · simp [indicator_of_notMem hx]

theorem airyForm_integrable_triple (s : ℝ) {f : ℝ → ℝ}
    (hf : MemLp f 2 (volume.restrict (Ioi s))) :
    let μ : Measure ℝ := volume.restrict (Ioi s)
    let ν : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
    Integrable (fun p : (ℝ × ℝ) × ℝ =>
      (f p.1.1 * airyAi (p.1.1 + p.2)) * (f p.1.2 * airyAi (p.1.2 + p.2)))
      ((μ.prod μ).prod ν) := by
  let μ : Measure ℝ := volume.restrict (Ioi s)
  let ν : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  let A (x u : ℝ) := f x * airyAi (x + u)
  let T (p : (ℝ × ℝ) × ℝ) := A p.1.1 p.2 * A p.1.2 p.2
  change Integrable T ((μ.prod μ).prod ν)
  have hAi : Continuous airyAi := contDiff_airyAi.continuous
  have hT : AEStronglyMeasurable T ((μ.prod μ).prod ν) := by
    exact (hf.aestronglyMeasurable.comp_fst.comp_fst.mul
      (hAi.comp ((continuous_fst.comp continuous_fst).add continuous_snd)).aestronglyMeasurable).mul
      (hf.aestronglyMeasurable.comp_snd.comp_fst.mul
        (hAi.comp ((continuous_snd.comp continuous_fst).add continuous_snd)).aestronglyMeasurable)
  have haiSq : Integrable (fun z : ℝ × ℝ => airyAi (z.1 + z.2) ^ 2) (μ.prod ν) :=
    (memLp_two_iff_integrable_sq (memLp_airyAi_add_prod s).aestronglyMeasurable).1
      (memLp_airyAi_add_prod s)
  have hslice : ∀ᵐ u ∂ν, MemLp (fun x => airyAi (x + u)) 2 μ := by
    filter_upwards [haiSq.prod_left_ae] with u hu
    exact (memLp_two_iff_integrable_sq
      (hAi.comp (continuous_id.add continuous_const)).aestronglyMeasurable).2 hu
  refine (integrable_prod_iff' hT).2 ⟨?_, ?_⟩
  · filter_upwards [hslice] with u hu
    have hAu : Integrable (fun x => A x u) μ := hf.integrable_mul hu
    exact hAu.mul_prod hAu
  · refine (haiSq.integral_prod_right.const_mul (‖hf.toLp f‖ ^ 2)).mono'
      hT.prod_swap.norm.integral_prod_right' ?_
    filter_upwards [hslice] with u hu
    change ‖∫ p : ℝ × ℝ, ‖A p.1 u * A p.2 u‖ ∂(μ.prod μ)‖ ≤
      ‖hf.toLp f‖ ^ 2 * ∫ x, airyAi (x + u) ^ 2 ∂μ
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun p => norm_nonneg _)]
    simp only [A, norm_mul]
    rw [integral_prod_mul (fun x => ‖f x‖ * ‖airyAi (x + u)‖)
      (fun x => ‖f x‖ * ‖airyAi (x + u)‖), ← sq]
    calc
      _ ≤ (‖hf.toLp f‖ * ‖hu.toLp _‖) ^ 2 :=
        pow_le_pow_left₀ (integral_nonneg fun x => mul_nonneg (norm_nonneg _) (norm_nonneg _))
          (airyForm_integral_norm_mul_le hf hu) 2
      _ = _ := by
        rw [mul_pow, airyForm_sq_norm_toLp hu]
        simp only [Real.norm_eq_abs, sq_abs]

end KPZDirectedLandscape.Airy
