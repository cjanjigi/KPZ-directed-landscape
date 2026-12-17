module

public import GaussianAnalysis.Frozen.BI.A9Stein.IsBoundedC1
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

@[expose] public section

open MeasureTheory
open scoped NNReal

namespace GaussianAnalysis

def satisfies_stein_identity {Ω : Type*} [MeasurableSpace Ω] (X : Ω → ℝ) (m : ℝ) (v : ℝ≥0)
    (P : Measure Ω) : Prop :=
  ∀ F : ℝ → ℝ, is_bounded_c1 F →
    Integrable (fun ω => (X ω - m) * F (X ω)) P ∧
    Integrable (fun ω => deriv F (X ω)) P ∧
    (∫ ω, (X ω - m) * F (X ω) ∂P) =
      (v : ℝ) * ∫ ω, deriv F (X ω) ∂P

end GaussianAnalysis

end
