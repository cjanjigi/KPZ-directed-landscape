module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.WithDensity
public import PathLaws.Frozen.KH.StationaryOneLevel.Environment
public import PathLaws.Frozen.KH.StationaryOneLevel.Hamiltonian
public import PathLaws.Frozen.KH.StationaryOneLevel.PositiveReal
public import PathLaws.Frozen.KH.StationaryOneLevel.Tilt
public import PathLaws.Frozen.KH.StationaryOneLevel.Truncation

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal

namespace PathLaws.StationaryOneLevel

noncomputable def weight (β : PositiveReal) (B : Environment) (x : ℝ) (k : Fin 2)
    (R : Truncation) (ℓ : Tilt β) (γ : ℝ) : ℝ :=
  Real.exp (ℓ.val * γ + β.val * hamiltonian B x k γ) *
    if ENNReal.ofReal γ < R.val then 1 else 0

end PathLaws.StationaryOneLevel

end
