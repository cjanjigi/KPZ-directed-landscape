module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.WithDensity
public import PathLaws.Frozen.KH.StationaryOneLevel.Environment
public import PathLaws.Frozen.KH.StationaryOneLevel.PositiveReal
public import PathLaws.Frozen.KH.StationaryOneLevel.SlopeIntegrand
public import PathLaws.Frozen.KH.StationaryOneLevel.SmoothingIntegrand

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal

namespace PathLaws.StationaryOneLevel

noncomputable def smoothing_domain (φ : ℝ → ℝ) (ε : PositiveReal) (B : Environment) : Prop :=
  ∀ (i : Fin 2) (t : ℝ),
    Integrable (smoothingIntegrand φ ε B i t) ∧
      Integrable (slopeIntegrand φ ε B i t)

end PathLaws.StationaryOneLevel

end
