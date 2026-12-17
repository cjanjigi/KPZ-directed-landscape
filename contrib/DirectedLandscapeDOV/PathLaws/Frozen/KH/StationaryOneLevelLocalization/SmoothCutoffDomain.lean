module

public import Mathlib.Algebra.Group.EvenFunction
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import PathLaws.Frozen.KH.StationaryOneLevel.Model
public import PathLaws.Frozen.KH.StationaryOneLevel.PositiveReal
public import PathLaws.Frozen.KH.StationaryOneLevel.Tilt
public import PathLaws.Frozen.KH.StationaryOneLevel.ZeroTilt
public import PathLaws.Frozen.KH.StationaryOneLevelLocalization.SmoothWeight
public import PathLaws.Frozen.KH.StationaryOneLevelLocalization.Velocity

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal ContDiff

namespace PathLaws.StationaryOneLevel

def smooth_cutoff_domain {β : PositiveReal} {φ : ℝ → ℝ} (M : Model β φ)
    (ε : PositiveReal) (A : ℝ≥0) (χ : ℝ → ℝ) : Prop :=
  ∀ (a : Icc (-(A : ℝ)) A) (ℓ : Tilt β),
    IntegrableOn (smoothWeight M ε χ a ℓ) (Ioi 0) ∧
    IntegrableOn (fun t => t * smoothWeight M ε χ a ℓ t) (Ioi 0) ∧
    IntegrableOn (fun t => |velocity M ε a t| * smoothWeight M ε χ a ℓ t) (Ioi 0) ∧
    IntegrableOn (fun t => deriv χ (a + t) * smoothWeight M ε (fun _ => 1) a (zeroTilt β) t) (Ioi 0) ∧
    0 < ∫ t in Ioi 0, smoothWeight M ε χ a ℓ t

end PathLaws.StationaryOneLevel

end
