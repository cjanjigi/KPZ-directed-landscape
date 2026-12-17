module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic

@[expose] public section

open scoped ContDiff

namespace GaussianAnalysis

def IsGaussianCutoff (C : ℝ) (n : ℕ) (χ : ℝ → ℝ) : Prop :=
  ContDiff ℝ ∞ χ ∧
  (∀ x, 0 ≤ χ x ∧ χ x ≤ 1) ∧
  (∀ x, |x| ≤ (n : ℝ) → χ x = 1) ∧
  (∀ x, 2 * (n : ℝ) ≤ |x| → χ x = 0) ∧
  (∀ x, |deriv χ x| ≤ C / (n : ℝ)) ∧
  (∀ x, |x| ≤ (n : ℝ) ∨ 2 * (n : ℝ) ≤ |x| → deriv χ x = 0)

end GaussianAnalysis

end
