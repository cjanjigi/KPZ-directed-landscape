module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.WithDensity

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal

namespace PathLaws.StationaryOneLevel

noncomputable def fourPoint (ψ : ℝ → ℝ) (x y η γ : ℝ) : ℝ :=
  ψ (y + η - x - γ) - ψ (y - x - γ) - ψ (y + η - x) + ψ (y - x)

end PathLaws.StationaryOneLevel

end
