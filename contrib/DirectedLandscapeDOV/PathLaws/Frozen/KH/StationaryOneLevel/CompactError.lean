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

noncomputable def compactError (K : Set ℝ) (f g : ℝ → ℝ) : ℝ≥0∞ :=
  ⨆ x : K, ENNReal.ofReal (|f x.val - g x.val|)

end PathLaws.StationaryOneLevel

end
