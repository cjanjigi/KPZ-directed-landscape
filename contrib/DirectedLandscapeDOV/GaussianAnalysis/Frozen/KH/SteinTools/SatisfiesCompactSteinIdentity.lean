module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.Algebra.Support

@[expose] public section

open MeasureTheory NNReal

namespace GaussianAnalysis

def satisfies_compact_stein_identity
    {Ω : Type*} [MeasurableSpace Ω] (X : Ω → ℝ) (m : ℝ) (v : ℝ≥0)
    (P : Measure Ω) : Prop :=
  ∀ f : ℝ → ℝ, ContDiff ℝ 1 f → HasCompactSupport f →
    Integrable (fun ω => (X ω - m) * f (X ω)) P ∧
      Integrable (fun ω => deriv f (X ω)) P ∧
      (∫ ω, (X ω - m) * f (X ω) ∂P) =
        (v : ℝ) * ∫ ω, deriv f (X ω) ∂P

end GaussianAnalysis

end
