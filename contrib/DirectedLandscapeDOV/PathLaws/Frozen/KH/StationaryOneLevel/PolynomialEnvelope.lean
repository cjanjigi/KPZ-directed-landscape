module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.WithDensity
public import PathLaws.Frozen.KH.StationaryOneLevel.Model
public import PathLaws.Frozen.KH.StationaryOneLevel.PositiveReal

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal

namespace PathLaws.StationaryOneLevel

noncomputable def polynomialEnvelope {β : PositiveReal} {φ : ℝ → ℝ} (M : Model β φ) : ℝ≥0∞ :=
  1 + ⨆ i : Fin 2, ⨆ t : ℝ, ENNReal.ofReal (|M.val i t| / (1 + |t| ^ (3 / 4 : ℝ)))

end PathLaws.StationaryOneLevel

end
