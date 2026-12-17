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
public import PathLaws.Frozen.KH.StationaryOCYBurke.RTerminalEnvironment

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace PathLaws.StationaryOCY.R

noncomputable def H {n : ℕ} (α : ℝ) (B : Environment n) (z : ℝ) (γ : JumpTimes n) : ℝ :=
  StationaryOCY.H (terminalEnvironment α B) z 0 γ

end PathLaws.StationaryOCY.R

end
