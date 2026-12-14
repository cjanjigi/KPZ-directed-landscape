module

public import KPZDirectedLandscape.Airy.CDF.Law
import KPZDirectedLandscape.Airy.FredholmLimit.DeterminantBounds
import KPZDirectedLandscape.Airy.Trace.Unconditional

/-! Properness of the Tracy–Widom GUE CDF and its canonical probability measure. -/

public section

namespace KPZDirectedLandscape.Airy

open Filter MeasureTheory Set
open scoped BigOperators ENNReal Topology

theorem tracyWidomGUE_mem_Icc (s : ℝ) : tracyWidomGUE s ∈ Icc 0 1 :=
  tracyWidomGUE_mem_Icc_of_inputs tracyWidomGUE_trace_bounds s

theorem tracyWidomGUE_zero_lt_one : tracyWidomGUE 0 < 1 :=
  tracyWidomGUE_zero_lt_one_of_inputs tracyWidomGUE_trace_bounds airyTrace_zero_pos

theorem monotone_tracyWidomGUE : Monotone tracyWidomGUE :=
  monotone_tracyWidomGUE_of_inputs tracyWidomGUE_le_of_le

theorem tendsto_tracyWidomGUE_atBot : Tendsto tracyWidomGUE atBot (𝓝 0) :=
  tendsto_tracyWidomGUE_atBot_of_inputs tracyWidomGUE_trace_bounds airyTrace_linear_lower

theorem tendsto_tracyWidomGUE_atTop : Tendsto tracyWidomGUE atTop (𝓝 1) :=
  tendsto_tracyWidomGUE_atTop_of_inputs tracyWidomGUE_trace_bounds

/-- The continuous Tracy–Widom GUE CDF as a Stieltjes function. -/
@[expose] noncomputable def tracyWidomGUEStieltjes : StieltjesFunction ℝ where
  toFun := tracyWidomGUE
  mono' := monotone_tracyWidomGUE
  right_continuous' := fun _ => continuous_tracyWidomGUE.continuousWithinAt

/-- The probability measure associated with the Tracy–Widom GUE CDF. -/
@[expose] noncomputable def tracyWidomGUELaw : ProbabilityMeasure ℝ :=
  ⟨tracyWidomGUEStieltjes.measure, tracyWidomGUEStieltjes.isProbabilityMeasure
    tendsto_tracyWidomGUE_atBot tendsto_tracyWidomGUE_atTop⟩

theorem cdf_tracyWidomGUELaw :
    ProbabilityTheory.cdf (tracyWidomGUELaw : Measure ℝ) = tracyWidomGUEStieltjes :=
  cdf_tracyWidomGUELaw_of_inputs tracyWidomGUE_le_of_le tracyWidomGUE_trace_bounds
    airyTrace_linear_lower

end KPZDirectedLandscape.Airy
