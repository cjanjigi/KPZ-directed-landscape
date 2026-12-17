module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.WithDensity
public import PathLaws.Frozen.KH.StationaryOneLevel.G
public import PathLaws.Frozen.KH.StationaryOneLevel.LowerVariables
public import PathLaws.Frozen.KH.StationaryOneLevel.Model
public import PathLaws.Frozen.KH.StationaryOneLevel.PositiveReal
public import PathLaws.Frozen.KH.StationaryOneLevel.UpperVariables

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal

namespace PathLaws.StationaryOneLevel

noncomputable def cornerVariables {β : PositiveReal} {φ : ℝ → ℝ} {p m : ℕ} (M : Model β φ) (c : ℝ)
    (s t : Fin p → ℝ≥0) (a : Fin (m + 1) → ℝ) :
    ((Fin p → ℝ) × (Fin m → ℝ)) × ℝ :=
  ((upperVariables M c s t, lowerVariables M a), G M 0 c)

end PathLaws.StationaryOneLevel

end
