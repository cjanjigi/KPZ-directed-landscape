module

public import Mathlib.Algebra.Group.EvenFunction
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal ContDiff

namespace PathLaws.StationaryOneLevel

def is_probability_density {X : Type*} [MeasurableSpace X] (μ : Measure X) (p : X → ℝ) : Prop :=
  (∀ x, 0 ≤ p x) ∧ Integrable p μ ∧ (∫ x, p x ∂μ) = 1

end PathLaws.StationaryOneLevel

end
