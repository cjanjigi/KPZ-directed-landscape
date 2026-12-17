module

public import Mathlib
public import PathLaws.Frozen.KM.OCYEnsemble.TodaState
public import PathLaws.Frozen.KM.OCYEnsemble.TriangleCoordinates
public import PathLaws.Frozen.KM.OCYEnsemble.WhittakerEnergy

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ContDiff

namespace PathLaws.Polymer.OCY

def whittaker_value (N : ℕ) (x : TodaState N) (r : ℝ) : Prop :=
  Integrable (fun u : TriangleCoordinates N => Real.exp (-whittakerEnergy N x u)) volume ∧
    0 < r ∧ r = ∫ u : TriangleCoordinates N, Real.exp (-whittakerEnergy N x u)

end PathLaws.Polymer.OCY

end
