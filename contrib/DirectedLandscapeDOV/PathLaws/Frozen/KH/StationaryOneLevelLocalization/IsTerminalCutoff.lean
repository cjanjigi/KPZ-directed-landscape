module

public import Mathlib.Algebra.Group.EvenFunction
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal ContDiff

namespace PathLaws.StationaryOneLevel

def is_terminal_cutoff (A : ℝ≥0) (χ : ℝ → ℝ) : Prop :=
  ContDiff ℝ ∞ χ ∧ (∀ r, 0 ≤ χ r ∧ χ r ≤ 1) ∧
    (HasCompactSupport χ ∨ χ = fun _ => 1) ∧
    ∀ a ∈ Icc (-(A : ℝ)) A, ∀ t ∈ Ioo (0 : ℝ) 1, χ (a + t) = 1

end PathLaws.StationaryOneLevel

end
