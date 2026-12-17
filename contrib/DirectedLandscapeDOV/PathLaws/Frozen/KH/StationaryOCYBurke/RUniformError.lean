module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Distributions.Gamma
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.HasLaw
public import Mathlib.Topology.Instances.ENNReal.Lemmas
public import PathLaws.Frozen.KH.StationaryOCYBurke.F
public import PathLaws.Frozen.KH.StationaryOCYBurke.L
public import PathLaws.Frozen.KH.StationaryOCYBurke.PositiveReal
public import PathLaws.Frozen.KH.StationaryOCYBurke.RAtTemperature
public import PathLaws.Frozen.KH.StationaryOCYBurke.RAtZero
public import PathLaws.Frozen.KH.StationaryOCYBurke.RModel
public import PathLaws.Frozen.KH.StationaryOneLevel.CompactError

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace PathLaws.StationaryOCY.R

noncomputable def uniformError {α : ℝ} {n : ℕ} (M : Model α n) (β : PositiveReal)
    (k : Fin (n + 1)) (J : Set ℝ) : ℝ≥0∞ :=
  StationaryOneLevel.compactError J
    (fun u => StationaryOCY.F (atTemperature M β) u k)
    (fun u => StationaryOCY.L (atZero M) u k)

end PathLaws.StationaryOCY.R

end
