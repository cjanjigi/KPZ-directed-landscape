module

public import KPZDirectedLandscape.Airy.Admissible.AiryFredholm
public import KPZDirectedLandscape.Airy.Trace.Diagonal
import KPZDirectedLandscape.Airy.Trace.TraceRight
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Order.Filter.AtTopBot.Field
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

/-!
# Range, monotonicity and tails of the Airy CDF

The finite-compression trace bounds control the range and tails of the
Fredholm determinant. Ordered compression supplies threshold monotonicity.
-/

public section

namespace KPZDirectedLandscape.Airy

open Filter MeasureTheory Set
open scoped BigOperators ENNReal Topology

theorem tracyWidomGUE_mem_Icc_of_inputs
    (h_tracyWidomGUE_trace_bounds : ∀ s : ℝ,
      max 0 (1 - airyTrace s) ≤ tracyWidomGUE s ∧
        tracyWidomGUE s ≤ Real.exp (-airyTrace s))
    (s : ℝ) : tracyWidomGUE s ∈ Icc 0 1 := by
  obtain ⟨hl, hu⟩ := h_tracyWidomGUE_trace_bounds s
  exact ⟨(le_max_left _ _).trans hl,
    hu.trans (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (airyTrace_nonneg s)))⟩

theorem tracyWidomGUE_zero_lt_one_of_inputs
    (h_tracyWidomGUE_trace_bounds : ∀ s : ℝ,
      max 0 (1 - airyTrace s) ≤ tracyWidomGUE s ∧
        tracyWidomGUE s ≤ Real.exp (-airyTrace s))
    (h_airyTrace_zero_pos : 0 < airyTrace 0) : tracyWidomGUE 0 < 1 :=
  (h_tracyWidomGUE_trace_bounds 0).2.trans_lt
    (Real.exp_lt_one_iff.mpr (neg_neg_of_pos h_airyTrace_zero_pos))

theorem monotone_tracyWidomGUE_of_inputs
    (h_tracyWidomGUE_le_of_le : ∀ {s t : ℝ}, s ≤ t → tracyWidomGUE s ≤ tracyWidomGUE t) :
    Monotone tracyWidomGUE :=
  fun _ _ hst => h_tracyWidomGUE_le_of_le hst

theorem tendsto_tracyWidomGUE_atBot_of_inputs
    (h_tracyWidomGUE_trace_bounds : ∀ s : ℝ,
      max 0 (1 - airyTrace s) ≤ tracyWidomGUE s ∧
        tracyWidomGUE s ≤ Real.exp (-airyTrace s))
    (h_airyTrace_linear_lower : ∃ c : ℝ, 0 < c ∧
      ∀ s : ℝ, s ≤ 0 → c * (-s) ≤ airyTrace s) :
    Tendsto tracyWidomGUE atBot (𝓝 0) := by
  obtain ⟨c, hc, hlower⟩ := h_airyTrace_linear_lower
  refine squeeze_zero'
    (Eventually.of_forall fun s => (tracyWidomGUE_mem_Icc_of_inputs
      h_tracyWidomGUE_trace_bounds s).1) ?_
    (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atBot hc))
  filter_upwards [eventually_le_atBot (0 : ℝ)] with s hs
  calc
    tracyWidomGUE s ≤ Real.exp (-airyTrace s) := (h_tracyWidomGUE_trace_bounds s).2
    _ ≤ Real.exp (c * s) := by
      apply Real.exp_le_exp.mpr
      simpa only [mul_neg, neg_neg] using neg_le_neg (hlower s hs)

theorem tendsto_tracyWidomGUE_atTop_of_inputs
    (h_tracyWidomGUE_trace_bounds : ∀ s : ℝ,
      max 0 (1 - airyTrace s) ≤ tracyWidomGUE s ∧
        tracyWidomGUE s ≤ Real.exp (-airyTrace s)) :
    Tendsto tracyWidomGUE atTop (𝓝 1) := by
  have hlower : Tendsto (fun s => 1 - airyTrace s) atTop (𝓝 (1 - 0)) :=
    tendsto_const_nhds.sub tendsto_airyTrace_atTop
  rw [sub_zero] at hlower
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlower tendsto_const_nhds
    (fun s => (le_max_right _ _).trans (h_tracyWidomGUE_trace_bounds s).1)
    (fun s => (tracyWidomGUE_mem_Icc_of_inputs h_tracyWidomGUE_trace_bounds s).2)

end KPZDirectedLandscape.Airy
