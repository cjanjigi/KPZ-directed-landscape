module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.WithDensity
public import PathLaws.Frozen.KH.StationaryOneLevel.FullCutoff
public import PathLaws.Frozen.KH.StationaryOneLevel.Model
public import PathLaws.Frozen.KH.StationaryOneLevel.PositiveReal
public import PathLaws.Frozen.KH.StationaryOneLevel.TruncatedQ
public import PathLaws.Frozen.KH.StationaryOneLevel.ZeroTilt

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal

namespace PathLaws.StationaryOneLevel

noncomputable def Q {β : PositiveReal} {φ : ℝ → ℝ} (M : Model β φ) (ε : ℝ≥0) (x : ℝ) (k : Fin 2) : Measure ℝ :=
  truncatedQ M ε x k fullCutoff (zeroTilt β)

end PathLaws.StationaryOneLevel

end
