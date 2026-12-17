module

public import PathLaws.Frozen.KH.ScalarLaws.IsCompactC1Test
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

@[expose] public section

open MeasureTheory Set

namespace PathLaws

def satisfies_gamma_stein_identity (ν : Measure ℝ) (a r : ℝ) : Prop :=
  ∀ f : ℝ → ℝ, is_compact_c1_test (Ioi 0) f →
    Integrable (fun g => g * deriv f g + (a - r * g) * f g) ν ∧
      (∫ g, g * deriv f g + (a - r * g) * f g ∂ν) = 0

end PathLaws

end
