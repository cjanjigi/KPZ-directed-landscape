module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.WithDensity
public import PathLaws.Frozen.KH.StationaryOneLevel.Model
public import PathLaws.Frozen.KH.StationaryOneLevel.PositiveReal
public import PathLaws.Frozen.KH.StationaryOneLevel.Q

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal

namespace PathLaws.StationaryOneLevel

noncomputable def entranceProbability
    {β : PositiveReal} {φ : ℝ → ℝ} (M : Model β φ) (ε : ℝ≥0) (x y : ℝ) (k : Fin 2) : ℝ :=
  ((Q M ε x 0) {γ | y - x < if k = 0 then 0 else γ}).toReal

end PathLaws.StationaryOneLevel

end
