module

public import GaussianAnalysis.Frozen.BI.A9Stein.IsBoundedC1
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

@[expose] public section

open MeasureTheory

namespace GaussianAnalysis

def satisfies_zero_variance_stein_identity {Ω : Type*} [MeasurableSpace Ω] (X : Ω → ℝ) (m : ℝ)
    (P : Measure Ω) : Prop :=
  ∀ F : ℝ → ℝ, is_bounded_c1 F →
    Integrable (fun ω => (X ω - m) * F (X ω)) P ∧
    (∫ ω, (X ω - m) * F (X ω) ∂P) = 0

end GaussianAnalysis

end
