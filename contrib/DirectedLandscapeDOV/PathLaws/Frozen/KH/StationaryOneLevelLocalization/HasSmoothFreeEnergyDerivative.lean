module

public import Mathlib.Algebra.Group.EvenFunction
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import PathLaws.Frozen.KH.StationaryOneLevel.Model
public import PathLaws.Frozen.KH.StationaryOneLevel.PositiveReal
public import PathLaws.Frozen.KH.StationaryOneLevel.ZeroTilt
public import PathLaws.Frozen.KH.StationaryOneLevelLocalization.SmoothWeight

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal ContDiff

namespace PathLaws.StationaryOneLevel

def has_smooth_free_energy_derivative {β : PositiveReal} {φ : ℝ → ℝ} (M : Model β φ)
    (ε : PositiveReal) (χ : ℝ → ℝ) (a v : ℝ) : Prop :=
  ∃ f : ℝ → ℝ, HasDerivAt f v a ∧ ∀ᶠ u in 𝓝 a,
    IntegrableOn (smoothWeight M ε χ u (zeroTilt β)) (Ioi 0) ∧
    0 < (∫ t in Ioi 0, smoothWeight M ε χ u (zeroTilt β) t) ∧
    f u = β.val⁻¹ * Real.log (∫ t in Ioi 0, smoothWeight M ε χ u (zeroTilt β) t)

end PathLaws.StationaryOneLevel

end
