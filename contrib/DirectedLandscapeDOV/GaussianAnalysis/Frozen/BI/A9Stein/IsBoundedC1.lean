module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic

@[expose] public section



namespace GaussianAnalysis

def is_bounded_c1 (F : ℝ → ℝ) : Prop :=
  ContDiff ℝ 1 F ∧
    ∃ C : ℝ, ∀ x, ‖F x‖ ≤ C ∧ ‖deriv F x‖ ≤ C

end GaussianAnalysis

end
