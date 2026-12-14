module

public import KPZDirectedLandscape.Airy.Gram.Kernel
public import Mathlib.Analysis.Calculus.Deriv.Basic
import KPZDirectedLandscape.Airy.Decay.FixedLine
import KPZDirectedLandscape.Airy.Derivatives.AiryEquation
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
The Airy differential equation converts the Gram integral into the Wronskian
quotient of Tracy–Widom, §I.A. The fixed-line bounds for both Airy factors
control the endpoint at infinity.
-/

public section

namespace KPZDirectedLandscape.Airy

open Filter MeasureTheory Set
open scoped BigOperators ENNReal Topology

private noncomputable def airyShiftedWronskian (x y u : ℝ) : ℝ :=
  airyAi (x + u) * deriv airyAi (y + u) - deriv airyAi (x + u) * airyAi (y + u)

private theorem hasDerivAt_airyShiftedWronskian (x y u : ℝ) :
    HasDerivAt (airyShiftedWronskian x y)
      ((y - x) * (airyAi (x + u) * airyAi (y + u))) u := by
  have hAi (z : ℝ) : HasDerivAt (fun v => airyAi (z + v)) (deriv airyAi (z + u)) u :=
    ((contDiff_airyAi.differentiable (by simp) (z + u)).hasDerivAt).comp_const_add z u
  have hAi' (z : ℝ) :
      HasDerivAt (fun v => deriv airyAi (z + v)) ((z + u) * airyAi (z + u)) u := by
    have h := (hasDerivAt_deriv_airyAi_moment (z + u)).differentiableAt.hasDerivAt
    rw [airyAi_ode] at h
    exact h.comp_const_add z u
  convert ((hAi x).mul (hAi' y)).sub ((hAi' x).mul (hAi y)) using 1
  · rfl
  · ring

private theorem tendsto_airy_shift_of_exp_bound {f : ℝ → ℝ} {C : ℝ}
    (h : ∀ t : ℝ, |f t| ≤ C * Real.exp (-t)) (x : ℝ) :
    Tendsto (fun u => f (x + u)) atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have htop : Tendsto (fun u : ℝ => (C * Real.exp (-x)) * Real.exp (-u)) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      Real.tendsto_exp_neg_atTop_nhds_zero.const_mul (C * Real.exp (-x))
  refine squeeze_zero (fun u => norm_nonneg (f (x + u))) ?_ htop
  intro u
  rw [Real.norm_eq_abs, mul_assoc, ← Real.exp_add, ← neg_add]
  exact h _

private theorem tendsto_airyShiftedWronskian (x y : ℝ) :
    Tendsto (airyShiftedWronskian x y) atTop (𝓝 0) := by
  obtain ⟨_, _, hAi⟩ := abs_airyAi_le_exp
  obtain ⟨_, _, hAi'⟩ := abs_deriv_airyAi_le_exp
  have h := ((tendsto_airy_shift_of_exp_bound hAi x).mul
    (tendsto_airy_shift_of_exp_bound hAi' y)).sub
    ((tendsto_airy_shift_of_exp_bound hAi' x).mul (tendsto_airy_shift_of_exp_bound hAi y))
  unfold airyShiftedWronskian
  simpa only [mul_zero, sub_zero] using h

theorem airyGramKernel_eq_quotient {x y : ℝ} (hxy : x ≠ y) :
    airyGramKernel x y = (airyAi x * deriv airyAi y - deriv airyAi x * airyAi y) / (x - y) := by
  have h := integral_Ioi_of_hasDerivAt_of_tendsto' (a := 0)
    (fun u _ => hasDerivAt_airyShiftedWronskian x y u)
    ((integrableOn_airyAi_mul x y).const_mul (y - x)) (tendsto_airyShiftedWronskian x y)
  rw [integral_const_mul, zero_sub] at h
  change (y - x) * airyGramKernel x y = -airyShiftedWronskian x y 0 at h
  apply (eq_div_iff (sub_ne_zero.mpr hxy)).mpr
  simp only [airyShiftedWronskian, add_zero] at h
  calc
    airyGramKernel x y * (x - y) = -((y - x) * airyGramKernel x y) := by ring
    _ = _ := by rw [h, neg_neg]

end KPZDirectedLandscape.Airy
