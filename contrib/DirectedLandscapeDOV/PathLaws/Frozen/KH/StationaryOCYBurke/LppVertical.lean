module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Distributions.Gamma
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.HasLaw
public import Mathlib.Topology.Instances.ENNReal.Lemmas
public import PathLaws.Frozen.KH.StationaryOCYBurke.L
public import PathLaws.Frozen.KH.StationaryOCYBurke.LastPassageModel

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace PathLaws.StationaryOCY

noncomputable def lppVertical {n : ℕ} (M : LastPassageModel n) (x : ℝ) (i : Fin n) : ℝ :=
  L M x i.succ - L M x i.castSucc

end PathLaws.StationaryOCY

end
