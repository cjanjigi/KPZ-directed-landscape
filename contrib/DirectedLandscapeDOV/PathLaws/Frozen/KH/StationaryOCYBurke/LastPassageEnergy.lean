module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Distributions.Gamma
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.HasLaw
public import Mathlib.Topology.Instances.ENNReal.Lemmas
public import PathLaws.Frozen.KH.StationaryOCYBurke.ClosedSimplex
public import PathLaws.Frozen.KH.StationaryOCYBurke.Environment
public import PathLaws.Frozen.KH.StationaryOCYBurke.H
public import PathLaws.Frozen.KH.StationaryOCYBurke.Jump

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace PathLaws.StationaryOCY

noncomputable def lastPassageEnergy {n : ℕ} (B : Environment n) (x : ℝ)
    (k : Fin (n + 1)) (γ : closedSimplex (n - k.val)) : ℝ :=
  H B x k γ.val - jump γ.val (Fin.last (n - k.val))

end PathLaws.StationaryOCY

end
