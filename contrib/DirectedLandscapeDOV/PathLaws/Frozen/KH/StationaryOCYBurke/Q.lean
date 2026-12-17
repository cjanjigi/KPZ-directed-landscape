module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Distributions.Gamma
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.HasLaw
public import Mathlib.Topology.Instances.ENNReal.Lemmas
public import PathLaws.Frozen.KH.StationaryOCYBurke.JumpTimes
public import PathLaws.Frozen.KH.StationaryOCYBurke.Model
public import PathLaws.Frozen.KH.StationaryOCYBurke.Normalization
public import PathLaws.Frozen.KH.StationaryOCYBurke.PositiveReal
public import PathLaws.Frozen.KH.StationaryOCYBurke.Reference
public import PathLaws.Frozen.KH.StationaryOCYBurke.Weight
public import PathLaws.Frozen.KH.StationaryOCYBurke.Z

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace PathLaws.StationaryOCY

noncomputable def Q {β : PositiveReal} {n : ℕ} (M : Model β n) (x : ℝ)
    (k : Fin (n + 1)) : Measure (JumpTimes (n - k.val)) :=
  (reference β (n - k.val)).withDensity
    (fun γ => ENNReal.ofReal (normalization β (n - k.val) * weight β M.val x k γ / Z M x k))

end PathLaws.StationaryOCY

end
