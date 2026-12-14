module

public import KPZDirectedLandscape.Airy.Trace.Diagonal
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
Integrating the exponential diagonal envelope gives the vanishing right tail
of the Airy trace.
-/

public section

namespace KPZDirectedLandscape.Airy

open Filter MeasureTheory Set
open scoped BigOperators ENNReal Topology

theorem tendsto_airyTrace_atTop : Tendsto airyTrace atTop (𝓝 0) := by
  obtain ⟨C, _, hK⟩ := norm_airyGramKernel_diag_le_exp
  have hbound (s : ℝ) : airyTrace s ≤ (C / 2) * Real.exp (-2 * s) := by
    calc
      airyTrace s ≤ ∫ x in Ioi s, C * Real.exp (-2 * x) :=
        integral_mono (integrableOn_airyGramKernel_diag s)
          ((integrableOn_exp_mul_Ioi (a := -2) (by norm_num) s).const_mul C)
          (fun x => by
            have hx := hK x
            rwa [Real.norm_eq_abs, abs_of_nonneg (airyGramKernel_diag_nonneg x)] at hx)
      _ = _ := by
        rw [integral_const_mul, integral_exp_mul_Ioi (by norm_num : (-2 : ℝ) < 0)]
        ring
  refine squeeze_zero airyTrace_nonneg hbound ?_
  have hscale : Tendsto (fun s : ℝ => -2 * s) atTop atBot :=
    tendsto_const_nhds.neg_mul_atTop (by norm_num) tendsto_id
  simpa only [Function.comp_apply, mul_zero] using (Real.tendsto_exp_atBot.comp hscale).const_mul (C / 2)

end KPZDirectedLandscape.Airy
