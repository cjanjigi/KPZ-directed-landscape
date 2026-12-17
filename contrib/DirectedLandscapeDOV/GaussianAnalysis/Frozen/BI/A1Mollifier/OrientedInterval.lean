module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

@[expose] public section

noncomputable section

open Set

namespace GaussianAnalysis

def orientedInterval (y : ℝ) : ℝ → ℝ :=
  (Ioc 0 y).indicator (fun _ => (1 : ℝ)) -
    (Ioc y 0).indicator (fun _ => (1 : ℝ))

end GaussianAnalysis

end
