module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Distributions.Gamma
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.HasLaw
public import Mathlib.Topology.Instances.ENNReal.Lemmas
public import PathLaws.Frozen.KH.StationaryOCYBurke.Environment
public import PathLaws.Frozen.KH.StationaryOCYBurke.H
public import PathLaws.Frozen.KH.StationaryOCYBurke.JumpTimes
public import PathLaws.Frozen.KH.StationaryOCYBurke.PositiveReal

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace PathLaws.StationaryOCY

noncomputable def weight {n : ℕ} (β : PositiveReal) (B : Environment n)
    (x : ℝ) (k : Fin (n + 1)) (γ : JumpTimes (n - k.val)) : ℝ :=
  Real.exp (β.val * H B x k γ)

end PathLaws.StationaryOCY

end
