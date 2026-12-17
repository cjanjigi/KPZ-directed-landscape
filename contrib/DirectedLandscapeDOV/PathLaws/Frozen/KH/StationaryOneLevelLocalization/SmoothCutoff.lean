module

public import Mathlib.Algebra.Group.EvenFunction
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import PathLaws.Frozen.KH.StationaryOneLevel.Model
public import PathLaws.Frozen.KH.StationaryOneLevel.PositiveReal
public import PathLaws.Frozen.KH.StationaryOneLevelLocalization.IsTerminalCutoff
public import PathLaws.Frozen.KH.StationaryOneLevelLocalization.SmoothCutoffDomain

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal ContDiff

namespace PathLaws.StationaryOneLevel

abbrev SmoothCutoff {β : PositiveReal} {φ : ℝ → ℝ} (M : Model β φ) (ε : PositiveReal) (A : ℝ≥0) :=
  {χ : ℝ → ℝ // is_terminal_cutoff A χ ∧ smooth_cutoff_domain M ε A χ}

end PathLaws.StationaryOneLevel

end
