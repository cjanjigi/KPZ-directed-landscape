module

public import KPZDirectedLandscape.Brownian.Fdd.Increment

/-! Relative continuous Brownian windows and their measurable coordinates. -/

public section

open MeasureTheory Set
open scoped NNReal Topology

namespace KPZDirectedLandscape.Brownian

/-- The relative path on the forward interval of length `T` starting at `s`. -/
@[expose] def window (s : ℝ) (T : ℝ≥0) (f : C(ℝ, ℝ)) : C(Icc (0 : ℝ) (T : ℝ), ℝ) :=
  (reanchor s f).comp ⟨Subtype.val, continuous_subtype_val⟩

theorem measurable_window (s : ℝ) (T : ℝ≥0) : Measurable (window s T) :=
  ContinuousMap.measurable_iff_eval.2 fun u =>
    (ContinuousMap.measurable_eval (s + (u : ℝ))).sub (ContinuousMap.measurable_eval s)

end KPZDirectedLandscape.Brownian
