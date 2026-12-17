module

public import Mathlib.Algebra.Group.EvenFunction
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import PathLaws.Frozen.KH.StationaryOneLevel.EnvironmentAtScale
public import PathLaws.Frozen.KH.StationaryOneLevel.Model
public import PathLaws.Frozen.KH.StationaryOneLevel.PositiveReal
public import PathLaws.Frozen.KH.StationaryOneLevel.ZeroTilt
public import PathLaws.Frozen.KH.StationaryOneLevelLocalization.SmoothCutoff
public import PathLaws.Frozen.KH.StationaryOneLevelLocalization.SmoothZ

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal ContDiff

namespace PathLaws.StationaryOneLevel

noncomputable def smoothG {β : PositiveReal} {φ : ℝ → ℝ} {M : Model β φ}
    {ε : PositiveReal} {A : ℝ≥0} (χ : SmoothCutoff M ε A) (a : Icc (-(A : ℝ)) A) : ℝ :=
  Real.exp (β.val * environment M ⟨ε.val, ε.property.le⟩ 1 a) / smoothZ χ a (zeroTilt β)

end PathLaws.StationaryOneLevel

end
