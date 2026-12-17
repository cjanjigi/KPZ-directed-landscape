module

public import Mathlib.Algebra.Group.EvenFunction
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal ContDiff

namespace PathLaws.StationaryOneLevel

abbrev CutoffScale (A : ℝ≥0) := {L : ℝ // (A : ℝ) + 1 < L}

end PathLaws.StationaryOneLevel

end
