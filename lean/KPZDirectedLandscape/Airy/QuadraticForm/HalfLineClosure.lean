module

public import KPZDirectedLandscape.Airy.Gram.Kernel
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Prod
import KPZDirectedLandscape.Airy.QuadraticForm.ProductEstimates
import KPZDirectedLandscape.Airy.QuadraticForm.FactorIdentity
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
Symmetric bounded cutoffs converge in half-line L². The product estimate
passes the compact-input quadratic-form bounds to the original input.
-/

public section

namespace KPZDirectedLandscape.Airy

open Filter MeasureTheory Set
open scoped BigOperators ENNReal Topology

private noncomputable abbrev airyFormCutoff (n : ℕ) (f : ℝ → ℝ) : ℝ → ℝ :=
  (Icc (-(n : ℝ)) (n : ℝ)).indicator f

private theorem hasCompactSupport_airyFormCutoff (n : ℕ) (f : ℝ → ℝ) :
    HasCompactSupport (airyFormCutoff n f) := by
  change IsCompact (closure (Function.support (airyFormCutoff n f)))
  have hK : IsCompact (Icc (-(n : ℝ)) (n : ℝ)) := isCompact_Icc
  refine hK.of_isClosed_subset isClosed_closure (closure_minimal ?_ isClosed_Icc)
  intro x hx
  by_contra hn
  exact hx (indicator_of_notMem hn _)

private theorem tendsto_airyFormCutoff {μ : Measure ℝ} {f : ℝ → ℝ} (hf : MemLp f 2 μ) :
    Tendsto (fun n : ℕ => (hf.indicator (s := Icc (-(n : ℝ)) (n : ℝ)) measurableSet_Icc).toLp
      (airyFormCutoff n f)) atTop (𝓝 (hf.toLp f)) := by
  let h (n : ℕ) : MemLp (airyFormCutoff n f) 2 μ := hf.indicator measurableSet_Icc
  have hevent (x : ℝ) : ∀ᶠ n in atTop, airyFormCutoff n f x = f x := by
    obtain ⟨N, hN⟩ := exists_nat_ge |x|
    filter_upwards [eventually_ge_atTop N] with n hn
    have hx : |x| ≤ (n : ℝ) := hN.trans (Nat.cast_le.mpr hn)
    exact indicator_of_mem (by simpa only [mem_Icc, abs_le] using hx) _
  have hsq :
      Tendsto (fun n => ∫ x, ‖airyFormCutoff n f x - f x‖ ^ 2 ∂μ) atTop (𝓝 0) := by
    simpa only [integral_zero] using
      (tendsto_integral_of_dominated_convergence (μ := μ)
        (F := fun n x => ‖airyFormCutoff n f x - f x‖ ^ 2) (f := fun _ => (0 : ℝ))
        (fun x => ‖f x‖ ^ 2)
        (fun n => ((h n).aestronglyMeasurable.sub hf.aestronglyMeasurable).norm.pow 2)
        (hf.integrable_norm_pow (p := 2) (by decide))
        (fun n => ae_of_all _ fun x => by
          by_cases hx : x ∈ Icc (-(n : ℝ)) (n : ℝ)
          · simpa [airyFormCutoff, hx] using sq_nonneg (f x)
          · simp [airyFormCutoff, hx])
        (ae_of_all _ fun x => by
          refine tendsto_const_nhds.congr' ?_
          filter_upwards [hevent x] with n hn
          simp [hn]))
  rw [tendsto_iff_dist_tendsto_zero]
  have hdist (n : ℕ) :
      dist ((h n).toLp (airyFormCutoff n f)) (hf.toLp f) =
        Real.sqrt (∫ x, ‖airyFormCutoff n f x - f x‖ ^ 2 ∂μ) := by
    rw [dist_eq_norm, ← MemLp.toLp_sub, airyForm_norm_toLp_eq_sqrt ((h n).sub hf)]
    rfl
  change Tendsto (fun n => dist ((h n).toLp (airyFormCutoff n f)) (hf.toLp f)) atTop (𝓝 0)
  simp_rw [hdist]
  simpa only [Real.sqrt_zero, Function.comp_def] using (Real.continuous_sqrt.tendsto 0).comp hsq

theorem airyGramKernel_quadraticForm (s : ℝ) {f : ℝ → ℝ}
    (hf : MemLp f 2 (volume.restrict (Ioi s))) :
    let μ : Measure ℝ := volume.restrict (Ioi s)
    let q := fun p : ℝ × ℝ => f p.1 * airyGramKernel p.1 p.2 * f p.2
    Integrable q (μ.prod μ) ∧ (∫ p, q p ∂(μ.prod μ)) ∈ Icc 0 (‖hf.toLp f‖ ^ 2) := by
  let μ : Measure ℝ := volume.restrict (Ioi s)
  let Q (g : ℝ → ℝ) := ∫ p : ℝ × ℝ, g p.1 * airyGramKernel p.1 p.2 * g p.2 ∂(μ.prod μ)
  let g (n : ℕ) := airyFormCutoff n f
  let hg (n : ℕ) : MemLp (g n) 2 μ := hf.indicator measurableSet_Icc
  let G (n : ℕ) := (hg n).toLp (g n)
  let F := hf.toLp f
  change Integrable (fun p : ℝ × ℝ => f p.1 * airyGramKernel p.1 p.2 * f p.2)
    (μ.prod μ) ∧ Q f ∈ Icc 0 (‖F‖ ^ 2)
  refine ⟨airyForm_integrable_pair s hf hf, ?_⟩
  have hG : Tendsto G atTop (𝓝 F) := tendsto_airyFormCutoff hf
  have hnorm : Tendsto (fun n => ‖G n‖) atTop (𝓝 ‖F‖) := hG.norm
  have hdist : Tendsto (fun n => ‖G n - F‖) atTop (𝓝 0) := by
    simpa only [dist_eq_norm] using tendsto_iff_dist_tendsto_zero.mp hG
  have hQ : Tendsto (fun n => Q (g n)) atTop (𝓝 (Q f)) := by
    rw [tendsto_iff_dist_tendsto_zero]
    let C := ‖(memLp_airyGramKernel_prod s).toLp _‖
    have hbound : Tendsto (fun n => C * (‖G n‖ + ‖F‖) * ‖G n - F‖) atTop (𝓝 0) := by
      simpa only [mul_zero] using
        (tendsto_const_nhds.mul (hnorm.add tendsto_const_nhds)).mul hdist
    refine squeeze_zero (fun n => dist_nonneg) (fun n => ?_) hbound
    rw [Real.dist_eq]
    have h := airyForm_abs_sub_le s (hg n) hf
    dsimp only at h
    rw [MemLp.toLp_sub (hg n) hf] at h
    exact h
  have hcompact (n : ℕ) : Q (g n) ∈ Icc 0 (‖G n‖ ^ 2) :=
    airyForm_compact_bounds s (hg n) (hasCompactSupport_airyFormCutoff n f)
  exact ⟨le_of_tendsto_of_tendsto' tendsto_const_nhds hQ (fun n => (hcompact n).1),
    le_of_tendsto_of_tendsto' hQ (hnorm.pow 2) (fun n => (hcompact n).2)⟩

end KPZDirectedLandscape.Airy
