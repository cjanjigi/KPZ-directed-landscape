module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.WithDensity
public import PathLaws.Frozen.KH.StationaryOneLevel.Environment
public import PathLaws.Frozen.KH.StationaryOneLevel.PositiveReal
public import PathLaws.Frozen.KH.StationaryOneLevel.SmoothingDomain
public import PathLaws.Frozen.KH.StationaryOneLevel.SmoothingIntegrand

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal

namespace PathLaws.StationaryOneLevel

noncomputable def mollifiedEnvironment (φ : ℝ → ℝ) (ε : PositiveReal)
    (B : {B : Environment // smoothing_domain φ ε B}) : Environment :=
  fun i t => ∫ r, smoothingIntegrand φ ε B.val i t r

end PathLaws.StationaryOneLevel

end
