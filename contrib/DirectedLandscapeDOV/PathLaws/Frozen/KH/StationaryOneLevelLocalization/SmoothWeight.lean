module

public import Mathlib.Algebra.Group.EvenFunction
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import PathLaws.Frozen.KH.StationaryOneLevel.EnvironmentAtScale
public import PathLaws.Frozen.KH.StationaryOneLevel.Hamiltonian
public import PathLaws.Frozen.KH.StationaryOneLevel.Model
public import PathLaws.Frozen.KH.StationaryOneLevel.PositiveReal
public import PathLaws.Frozen.KH.StationaryOneLevel.Tilt

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal ContDiff

namespace PathLaws.StationaryOneLevel

noncomputable def smoothWeight {β : PositiveReal} {φ : ℝ → ℝ} (M : Model β φ)
    (ε : PositiveReal) (χ : ℝ → ℝ) (a : ℝ) (ℓ : Tilt β) (t : ℝ) : ℝ :=
  χ (a + t) * Real.exp (ℓ.val * t + β.val *
    (hamiltonian (environment M ⟨ε.val, ε.property.le⟩) a 0 t - t))

end PathLaws.StationaryOneLevel

end
