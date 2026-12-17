module

public import Mathlib.Algebra.Group.EvenFunction
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import PathLaws.Frozen.KH.StationaryOneLevel.PositiveReal
public import PathLaws.Frozen.KH.StationaryOneLevel.Tilt

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal ContDiff

namespace PathLaws.StationaryOneLevel

noncomputable def halfTilt (β : PositiveReal) : Tilt β :=
  ⟨β.val / 2, div_nonneg β.property.le zero_le_two, half_lt_self β.property⟩

end PathLaws.StationaryOneLevel

end
