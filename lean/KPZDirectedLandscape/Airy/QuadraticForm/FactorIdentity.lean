module

public import KPZDirectedLandscape.Airy.Gram.ProductL2
import KPZDirectedLandscape.Airy.QuadraticForm.CompactInputs
import Mathlib.MeasureTheory.Integral.Prod

/-!
For compactly supported half-line inputs, Fubini identifies the Gram
quadratic form with the squared norm of the restricted Airy transform.
-/

public section

namespace KPZDirectedLandscape.Airy

open Filter MeasureTheory Set
open scoped BigOperators ENNReal Topology

private theorem airyForm_eq_integral_sq (s : ℝ) {f : ℝ → ℝ}
    (hf : MemLp f 2 (volume.restrict (Ioi s))) :
    let μ : Measure ℝ := volume.restrict (Ioi s)
    (∫ p : ℝ × ℝ, f p.1 * airyGramKernel p.1 p.2 * f p.2 ∂(μ.prod μ)) =
      ∫ u in Ioi (0 : ℝ), (∫ x, f x * airyAi (x + u) ∂μ) ^ 2 := by
  let μ : Measure ℝ := volume.restrict (Ioi s)
  let ν : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  let T (p : ℝ × ℝ) (u : ℝ) := (f p.1 * airyAi (p.1 + u)) * (f p.2 * airyAi (p.2 + u))
  have hT : Integrable (Function.uncurry T) ((μ.prod μ).prod ν) :=
    airyForm_integrable_triple s hf
  calc
    _ = ∫ p : ℝ × ℝ, ∫ u, T p u ∂ν ∂(μ.prod μ) := by
      apply integral_congr_ae
      exact ae_of_all _ fun p => by
        have hprod (u : ℝ) :
            T p u = f p.1 * (airyAi (p.1 + u) * airyAi (p.2 + u)) * f p.2 := by
          unfold T
          ring
        simp_rw [hprod, integral_mul_const, integral_const_mul]
        rfl
    _ = ∫ u, ∫ p : ℝ × ℝ, T p u ∂(μ.prod μ) ∂ν := integral_integral_swap hT
    _ = _ := by
      apply integral_congr_ae
      exact ae_of_all _ fun u => by
        dsimp only
        rw [sq]
        exact integral_prod_mul (fun x => f x * airyAi (x + u))
          (fun x => f x * airyAi (x + u))

theorem airyForm_compact_bounds (s : ℝ) {f : ℝ → ℝ}
    (hf : MemLp f 2 (volume.restrict (Ioi s))) (hc : HasCompactSupport f) :
    let μ : Measure ℝ := volume.restrict (Ioi s)
    (∫ p : ℝ × ℝ, f p.1 * airyGramKernel p.1 p.2 * f p.2 ∂(μ.prod μ)) ∈
      Icc 0 (‖hf.toLp f‖ ^ 2) := by
  let F := (airyForm_memLp_zeroExtension s hf).toLp (fun x => Complex.ofReal ((Ioi s).indicator f x))
  let A := airyTransform F
  have hA := Lp.memLp A
  have hnorm :
      (∫ u in Ioi (0 : ℝ), (∫ x in Ioi s, f x * airyAi (x + u)) ^ 2) =
        ∫ u in Ioi (0 : ℝ), ‖A u‖ ^ 2 := by
    apply integral_congr_ae
    filter_upwards [ae_mono (Measure.restrict_le_self (s := Ioi (0 : ℝ)))
      (airyForm_transform_zeroExtension s hf hc)] with u hu
    change A u = _ at hu
    rw [hu, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  dsimp only
  rw [airyForm_eq_integral_sq s hf, hnorm]
  refine ⟨integral_nonneg (fun u => sq_nonneg ‖A u‖), ?_⟩
  calc
    _ ≤ ∫ u, ‖A u‖ ^ 2 :=
      integral_mono_measure Measure.restrict_le_self (ae_of_all _ fun u => sq_nonneg ‖A u‖)
        (hA.integrable_norm_pow (p := 2) (by decide))
    _ = ‖A‖ ^ 2 := by
      rw [← airyForm_sq_norm_toLp hA, Lp.toLp_coeFn]
    _ = ‖hf.toLp f‖ ^ 2 := by
      rw [show ‖A‖ = ‖F‖ from norm_airyTransform F]
      exact airyForm_sq_norm_zeroExtension s hf

end KPZDirectedLandscape.Airy
