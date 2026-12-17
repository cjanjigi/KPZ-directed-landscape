module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.WithDensity
public import PathLaws.Frozen.KH.StationaryOneLevel.Model
public import PathLaws.Frozen.KH.StationaryOneLevel.OriginalPath
public import PathLaws.Frozen.KH.StationaryOneLevel.PositiveReal

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal

namespace PathLaws.StationaryOneLevel

noncomputable def compactMaximum {β : PositiveReal} {φ : ℝ → ℝ}
    (M : Model β φ) (R : ℝ≥0) : ℝ :=
  max ‖(originalPath M 0).restrict (Set.Icc (-(R : ℝ)) R)‖
    ‖(originalPath M 1).restrict (Set.Icc (-(R : ℝ)) R)‖

end PathLaws.StationaryOneLevel

end
