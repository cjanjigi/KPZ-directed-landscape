module

public import KPZDirectedLandscape.Brownian.Fdd.Increment

/-! Integrability of the normalized complex exponential of a Brownian increment. -/

public section

open MeasureTheory ProbabilityTheory
open scoped NNReal Topology

namespace KPZDirectedLandscape.Brownian

/-- The normalized complex exponential of the centered endpoint increment. -/
@[expose] noncomputable def endpointWeight (s : ℝ) (T : ℝ≥0) (lam : ℂ)
    (f : C(ℝ, ℝ)) : ℂ :=
  Complex.exp (lam * (↑(f (s + T) - f s) : ℂ) - (↑(T : ℝ) : ℂ) * lam ^ 2)

theorem integrable_endpointWeight {W : PathLaw} (hW : is_two_sided_wiener₂ W)
    (s : ℝ) (T : ℝ≥0) (lam : ℂ) :
    Integrable (endpointWeight s T lam) (W : Measure C(ℝ, ℝ)) := by
  by_cases hT : T = 0
  · subst T
    have hzero : endpointWeight s 0 lam = fun _ => 1 := by
      funext f
      simp [endpointWeight]
    rw [hzero]
    exact integrable_const 1
  have hlaw : HasLaw (fun f : C(ℝ, ℝ) => f (s + T) - f s)
      (gaussianReal 0 (2 * T)) (W : Measure C(ℝ, ℝ)) := by
    simpa only [add_sub_cancel_left, zero_mul, abs_of_nonneg (NNReal.coe_nonneg T),
      Real.toNNReal_coe] using hasLaw_increment hW s (s + T)
  let c : ℂ := (↑(T : ℝ) : ℂ) * lam ^ 2
  have hm : Integrable (fun x : ℝ => Real.exp (lam.re * x) * Real.exp (-c.re))
      (gaussianReal 0 (2 * T)) :=
    (integrable_exp_mul_gaussianReal lam.re).mul_const _
  have hn : Integrable (fun f => ‖endpointWeight s T lam f‖) (W : Measure C(ℝ, ℝ)) := by
    refine (hlaw.integrable_comp hm).congr (Filter.Eventually.of_forall fun f => ?_)
    change Real.exp (lam.re * (f (s + T) - f s)) * Real.exp (-c.re) =
      ‖Complex.exp (lam * (↑(f (s + T) - f s) : ℂ) - c)‖
    have hre (x : ℝ) : (lam * (x : ℂ)).re = lam.re * x := by
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    rw [Complex.norm_exp, Complex.sub_re, hre, ← Real.exp_add]
    rfl
  have hmeas : AEStronglyMeasurable (endpointWeight s T lam) (W : Measure C(ℝ, ℝ)) := by
    apply Measurable.aestronglyMeasurable
    unfold endpointWeight
    fun_prop
  exact (integrable_norm_iff hmeas).mp hn

end KPZDirectedLandscape.Brownian
