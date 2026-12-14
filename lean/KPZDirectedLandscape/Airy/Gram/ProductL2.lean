module

public import KPZDirectedLandscape.Airy.Gram.Kernel
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Prod
import KPZDirectedLandscape.Airy.Decay.FixedLine
import KPZDirectedLandscape.Airy.Derivatives.Differentiate
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Prod

/-!
Square integrability of the Airy factor and Gram kernel on their product
half-lines follows from a common separated exponential square bound.
-/

public section

namespace KPZDirectedLandscape.Airy

open Filter MeasureTheory Set
open scoped BigOperators ENNReal Topology

private theorem integrable_airy_exp_prod (A s t : ℝ) :
    Integrable (fun p : ℝ × ℝ => (A * Real.exp (-2 * p.1)) * Real.exp (-2 * p.2))
      ((volume.restrict (Ioi s)).prod (volume.restrict (Ioi t))) := by
  have hf : IntegrableOn (fun x : ℝ => A * Real.exp (-2 * x)) (Ioi s) :=
    (integrableOn_exp_mul_Ioi (a := -2) (by norm_num) s).const_mul A
  have hg : IntegrableOn (fun y : ℝ => Real.exp (-2 * y)) (Ioi t) :=
    integrableOn_exp_mul_Ioi (a := -2) (by norm_num) t
  exact hf.mul_prod hg

private theorem memLp_two_of_airy_product_bound {f : ℝ × ℝ → ℝ} (hf : Continuous f)
    {C : ℝ} (hbound : ∀ p, ‖f p‖ ≤ C * Real.exp (-p.1) * Real.exp (-p.2))
    (s t : ℝ) :
    MemLp f 2 ((volume.restrict (Ioi s)).prod (volume.restrict (Ioi t))) := by
  apply (memLp_two_iff_integrable_sq hf.aestronglyMeasurable).mpr
  refine (integrable_airy_exp_prod (C ^ 2) s t).mono'
    (hf.pow 2).aestronglyMeasurable (Eventually.of_forall fun p => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  calc
    f p ^ 2 = ‖f p‖ ^ 2 := by rw [Real.norm_eq_abs, sq_abs]
    _ ≤ (C * Real.exp (-p.1) * Real.exp (-p.2)) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (hbound p) _
    _ = _ := by
      rw [show -2 * p.1 = -p.1 + -p.1 by ring, show -2 * p.2 = -p.2 + -p.2 by ring,
        Real.exp_add, Real.exp_add]
      ring

theorem memLp_airyAi_add_prod (s : ℝ) :
    MemLp (fun p : ℝ × ℝ => airyAi (p.1 + p.2)) 2
      ((volume.restrict (Ioi s)).prod (volume.restrict (Ioi (0 : ℝ)))) := by
  obtain ⟨C, _, hAi⟩ := abs_airyAi_le_exp
  refine memLp_two_of_airy_product_bound (C := C)
    (contDiff_airyAi.continuous.comp (continuous_fst.add continuous_snd)) (fun p => ?_) s 0
  rw [Real.norm_eq_abs, mul_assoc, ← Real.exp_add, ← neg_add]
  exact hAi _

theorem memLp_airyGramKernel_prod (s : ℝ) :
    MemLp (Function.uncurry airyGramKernel) 2 ((volume.restrict (Ioi s)).prod
      (volume.restrict (Ioi s))) := by
  obtain ⟨C, _, hK⟩ := norm_airyGramKernel_le_exp
  exact memLp_two_of_airy_product_bound continuous_airyGramKernel
    (fun p => hK p.1 p.2) s s

end KPZDirectedLandscape.Airy
