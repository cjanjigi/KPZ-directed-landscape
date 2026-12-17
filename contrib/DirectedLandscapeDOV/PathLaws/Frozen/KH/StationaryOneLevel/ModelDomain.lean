module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.WithDensity
public import PathLaws.Frozen.KH.StationaryOneLevel.Environment
public import PathLaws.Frozen.KH.StationaryOneLevel.IntegralDomain
public import PathLaws.Frozen.KH.StationaryOneLevel.MollifiedEnvironment
public import PathLaws.Frozen.KH.StationaryOneLevel.PositiveReal
public import PathLaws.Frozen.KH.StationaryOneLevel.SmoothingDomain

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal

namespace PathLaws.StationaryOneLevel

noncomputable def model_domain (β : PositiveReal) (φ : ℝ → ℝ) (B : Environment) : Prop :=
  (∀ i, Continuous (B i)) ∧ integral_domain β B ∧
    ∀ ε : PositiveReal, ∃ h : smoothing_domain φ ε B,
      integral_domain β (mollifiedEnvironment φ ε ⟨B, h⟩)

end PathLaws.StationaryOneLevel

end
