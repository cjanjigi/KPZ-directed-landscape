module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.MeasureTheory.Measure.Basic

@[expose] public section

open MeasureTheory

namespace GaussianAnalysis

def HasAEC1ScalarSections {R : Type*} [MeasurableSpace R]
    (μ : Measure R) (q : ℝ × R → ℝ) : Prop :=
  ∀ᵐ r ∂μ, ContDiff ℝ 1 (fun b => q (b, r))

end GaussianAnalysis

end
