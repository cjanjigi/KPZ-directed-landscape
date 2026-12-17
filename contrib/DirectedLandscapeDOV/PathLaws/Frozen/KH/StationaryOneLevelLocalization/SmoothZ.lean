module

public import Mathlib.Algebra.Group.EvenFunction
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import PathLaws.Frozen.KH.StationaryOneLevel.Model
public import PathLaws.Frozen.KH.StationaryOneLevel.PositiveReal
public import PathLaws.Frozen.KH.StationaryOneLevel.Tilt
public import PathLaws.Frozen.KH.StationaryOneLevelLocalization.SmoothCutoff
public import PathLaws.Frozen.KH.StationaryOneLevelLocalization.SmoothWeight

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal ContDiff

namespace PathLaws.StationaryOneLevel

noncomputable def smoothZ {β : PositiveReal} {φ : ℝ → ℝ} {M : Model β φ}
    {ε : PositiveReal} {A : ℝ≥0} (χ : SmoothCutoff M ε A) (a : Icc (-(A : ℝ)) A) (ℓ : Tilt β) : ℝ :=
  ∫ t in Ioi 0, smoothWeight M ε χ.val a ℓ t

end PathLaws.StationaryOneLevel

end
