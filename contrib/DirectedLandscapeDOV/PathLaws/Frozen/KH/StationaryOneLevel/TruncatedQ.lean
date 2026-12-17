module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.WithDensity
public import PathLaws.Frozen.KH.StationaryOneLevel.Density
public import PathLaws.Frozen.KH.StationaryOneLevel.Model
public import PathLaws.Frozen.KH.StationaryOneLevel.PositiveReal
public import PathLaws.Frozen.KH.StationaryOneLevel.Reference
public import PathLaws.Frozen.KH.StationaryOneLevel.Tilt
public import PathLaws.Frozen.KH.StationaryOneLevel.Truncation

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal

namespace PathLaws.StationaryOneLevel

noncomputable def truncatedQ {β : PositiveReal} {φ : ℝ → ℝ} (M : Model β φ) (ε : ℝ≥0) (x : ℝ) (k : Fin 2)
    (R : Truncation) (ℓ : Tilt β) : Measure ℝ :=
  (reference β k).withDensity (fun γ => ENNReal.ofReal (density M ε x k R ℓ γ))

end PathLaws.StationaryOneLevel

end
