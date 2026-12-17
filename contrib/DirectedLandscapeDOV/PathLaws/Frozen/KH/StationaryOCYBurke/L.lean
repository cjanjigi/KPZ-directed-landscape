module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Distributions.Gamma
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.HasLaw
public import Mathlib.Topology.Instances.ENNReal.Lemmas
public import PathLaws.Frozen.KH.StationaryOCYBurke.LastPassageEnergy
public import PathLaws.Frozen.KH.StationaryOCYBurke.LastPassageModel

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace PathLaws.StationaryOCY

noncomputable def L {n : ℕ} (M : LastPassageModel n) (x : ℝ) (k : Fin (n + 1)) : ℝ :=
  sSup (range (lastPassageEnergy M.val x k))

end PathLaws.StationaryOCY

end
