module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.WithDensity
public import PathLaws.Frozen.KH.StationaryOneLevel.Environment
public import PathLaws.Frozen.KH.StationaryOneLevel.Normalization
public import PathLaws.Frozen.KH.StationaryOneLevel.PositiveReal
public import PathLaws.Frozen.KH.StationaryOneLevel.Reference
public import PathLaws.Frozen.KH.StationaryOneLevel.Tilt
public import PathLaws.Frozen.KH.StationaryOneLevel.Truncation
public import PathLaws.Frozen.KH.StationaryOneLevel.Weight

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal

namespace PathLaws.StationaryOneLevel

noncomputable def integral_domain (β : PositiveReal) (B : Environment) : Prop :=
  ∀ (x : ℝ) (k : Fin 2) (R : Truncation) (ℓ : Tilt β),
    Integrable (weight β B x k R ℓ) (reference β k) ∧
      0 < normalization β k * ∫ γ, weight β B x k R ℓ γ ∂reference β k

end PathLaws.StationaryOneLevel

end
