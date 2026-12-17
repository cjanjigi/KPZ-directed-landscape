module

public import Mathlib.Algebra.Group.EvenFunction
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import PathLaws.Frozen.KH.StationaryOneLevelLocalization.CutoffScale

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal ContDiff

namespace PathLaws.StationaryOneLevel

noncomputable def scaledCutoff {A : ℝ≥0} (χ : ℝ → ℝ) (L : CutoffScale A) (r : ℝ) : ℝ := χ (r / L.val)

end PathLaws.StationaryOneLevel

end
