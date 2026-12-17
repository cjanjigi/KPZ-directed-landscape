module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.WithDensity
public import PathLaws.Frozen.KH.StationaryOneLevel.EntranceProbability
public import PathLaws.Frozen.KH.StationaryOneLevel.Model
public import PathLaws.Frozen.KH.StationaryOneLevel.PositiveReal
public import PathLaws.Frozen.KH.StationaryOneLevel.TerminalProbability

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal

namespace PathLaws.StationaryOneLevel

noncomputable def limitKernel {β : PositiveReal} {φ : ℝ → ℝ} (M : Model β φ) (k : Fin 2) (x y : ℝ) : ℝ :=
  terminalProbability M 0 x - entranceProbability M 0 x y k -
    if y = x ∧ k = 0 then 1 / 2 else 0

end PathLaws.StationaryOneLevel

end
