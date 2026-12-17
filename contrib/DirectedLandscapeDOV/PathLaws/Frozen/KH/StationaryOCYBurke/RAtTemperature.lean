module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Distributions.Gamma
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.HasLaw
public import Mathlib.Topology.Instances.ENNReal.Lemmas
public import PathLaws.Frozen.KH.StationaryOCYBurke.Model
public import PathLaws.Frozen.KH.StationaryOCYBurke.PositiveReal
public import PathLaws.Frozen.KH.StationaryOCYBurke.RModel
public import PathLaws.Frozen.KH.StationaryOCYBurke.RTerminalEnvironment

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace PathLaws.StationaryOCY.R

noncomputable def atTemperature {α : ℝ} {n : ℕ} (M : Model α n) (β : PositiveReal) :
    StationaryOCY.Model β n := ⟨terminalEnvironment α M.val, M.property.1 β⟩

end PathLaws.StationaryOCY.R

end
