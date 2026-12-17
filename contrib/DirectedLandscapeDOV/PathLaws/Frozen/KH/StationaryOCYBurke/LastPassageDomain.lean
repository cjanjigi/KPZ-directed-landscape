module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Distributions.Gamma
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.HasLaw
public import Mathlib.Topology.Instances.ENNReal.Lemmas
public import PathLaws.Frozen.KH.StationaryOCYBurke.Environment
public import PathLaws.Frozen.KH.StationaryOCYBurke.LastPassageEnergy

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace PathLaws.StationaryOCY

def last_passage_domain {n : ℕ} (B : Environment n) : Prop :=
  ∀ (x : ℝ) (k : Fin (n + 1)), BddAbove (range (lastPassageEnergy B x k))

end PathLaws.StationaryOCY

end
