module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Group.Indicator

@[expose] public section

namespace PathLaws

noncomputable def orientedIntervalIndicator (a b : ℝ) : ℝ → ℝ :=
  fun z =>
    (Set.Ioc a b).indicator (fun _ : ℝ => (1 : ℝ)) z -
    (Set.Ioc b a).indicator (fun _ : ℝ => (1 : ℝ)) z

end PathLaws

end
