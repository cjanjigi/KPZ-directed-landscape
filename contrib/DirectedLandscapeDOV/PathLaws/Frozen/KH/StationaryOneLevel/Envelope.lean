module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.WithDensity
public import PathLaws.Frozen.KH.StationaryOneLevel.PolynomialEnvelope
public import PathLaws.Frozen.KH.StationaryOneLevel.PolynomialModel
public import PathLaws.Frozen.KH.StationaryOneLevel.PositiveReal

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal

namespace PathLaws.StationaryOneLevel

noncomputable def envelope {β : PositiveReal} {φ : ℝ → ℝ} (M : PolynomialModel β φ) : ℝ :=
  (polynomialEnvelope M.val).toReal

end PathLaws.StationaryOneLevel

end
