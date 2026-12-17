module

public import Mathlib.Algebra.Group.EvenFunction
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal ContDiff

namespace PathLaws.StationaryOneLevel

def is_cutoff_profile (χ : ℝ → ℝ) : Prop :=
  ContDiff ℝ ∞ χ ∧ Function.Even χ ∧ (∀ r, 0 ≤ χ r ∧ χ r ≤ 1) ∧
    (∀ r, |r| ≤ 1 → χ r = 1) ∧ (∀ r, 2 ≤ |r| → χ r = 0) ∧
    AntitoneOn χ (Ici 0)

end PathLaws.StationaryOneLevel

end
