module

public import KPZDirectedLandscape.Airy.CDF.Properness
public import KPZDirectedLandscape.Airy.CDF.ThresholdContinuity
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.CDF

/-!
# The Tracy–Widom GUE probability law

The continuous Airy determinant defines a Stieltjes function. Its two limits
give the associated measure total mass one, and its CDF is the given function.
-/

public section

namespace KPZDirectedLandscape.Airy

open Filter MeasureTheory Set
open scoped BigOperators ENNReal Topology

/-- Stieltjes function of the Airy Fredholm determinant, given threshold comparison. -/
@[expose] noncomputable def tracyWidomGUEStieltjes_of_inputs
    (h_tracyWidomGUE_le_of_le : ∀ {s t : ℝ}, s ≤ t → tracyWidomGUE s ≤ tracyWidomGUE t) :
    StieltjesFunction ℝ where
  toFun := tracyWidomGUE
  mono' := monotone_tracyWidomGUE_of_inputs h_tracyWidomGUE_le_of_le
  right_continuous' := fun _ => continuous_tracyWidomGUE.continuousWithinAt

/-- Probability measure of the Airy Fredholm determinant, given its comparison and trace inputs. -/
@[expose] noncomputable def tracyWidomGUELaw_of_inputs
    (h_tracyWidomGUE_le_of_le : ∀ {s t : ℝ}, s ≤ t → tracyWidomGUE s ≤ tracyWidomGUE t)
    (h_tracyWidomGUE_trace_bounds : ∀ s : ℝ,
      max 0 (1 - airyTrace s) ≤ tracyWidomGUE s ∧
        tracyWidomGUE s ≤ Real.exp (-airyTrace s))
    (h_airyTrace_linear_lower : ∃ c : ℝ, 0 < c ∧
      ∀ s : ℝ, s ≤ 0 → c * (-s) ≤ airyTrace s) :
    ProbabilityMeasure ℝ :=
  ⟨(tracyWidomGUEStieltjes_of_inputs h_tracyWidomGUE_le_of_le).measure,
    (tracyWidomGUEStieltjes_of_inputs h_tracyWidomGUE_le_of_le).isProbabilityMeasure
      (tendsto_tracyWidomGUE_atBot_of_inputs h_tracyWidomGUE_trace_bounds
        h_airyTrace_linear_lower)
      (tendsto_tracyWidomGUE_atTop_of_inputs h_tracyWidomGUE_trace_bounds)⟩

theorem cdf_tracyWidomGUELaw_of_inputs
    (h_tracyWidomGUE_le_of_le : ∀ {s t : ℝ}, s ≤ t → tracyWidomGUE s ≤ tracyWidomGUE t)
    (h_tracyWidomGUE_trace_bounds : ∀ s : ℝ,
      max 0 (1 - airyTrace s) ≤ tracyWidomGUE s ∧
        tracyWidomGUE s ≤ Real.exp (-airyTrace s))
    (h_airyTrace_linear_lower : ∃ c : ℝ, 0 < c ∧
      ∀ s : ℝ, s ≤ 0 → c * (-s) ≤ airyTrace s) :
    ProbabilityTheory.cdf
      (tracyWidomGUELaw_of_inputs h_tracyWidomGUE_le_of_le h_tracyWidomGUE_trace_bounds
        h_airyTrace_linear_lower : Measure ℝ) =
      tracyWidomGUEStieltjes_of_inputs h_tracyWidomGUE_le_of_le :=
  ProbabilityTheory.cdf_measure_stieltjesFunction
    (tracyWidomGUEStieltjes_of_inputs h_tracyWidomGUE_le_of_le)
    (tendsto_tracyWidomGUE_atBot_of_inputs h_tracyWidomGUE_trace_bounds
      h_airyTrace_linear_lower)
    (tendsto_tracyWidomGUE_atTop_of_inputs h_tracyWidomGUE_trace_bounds)

end KPZDirectedLandscape.Airy
