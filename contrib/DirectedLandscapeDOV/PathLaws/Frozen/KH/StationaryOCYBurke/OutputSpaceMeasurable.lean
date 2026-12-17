module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Distributions.Gamma
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.HasLaw
public import Mathlib.Topology.Instances.ENNReal.Lemmas
public import PathLaws.Frozen.KH.StationaryOCYBurke.DownRightPath
public import PathLaws.Frozen.KH.StationaryOCYBurke.HorizontalInterval
public import PathLaws.Frozen.KH.StationaryOCYBurke.OutputSpace

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace PathLaws.StationaryOCY

instance outputSpaceMeasurable {n : ℕ+} (x : DownRightPath n)
    (j : Fin (n.val + 1) ⊕ Fin n.val) : MeasurableSpace (OutputSpace x j) := by
  cases j with
  | inl k => exact inferInstanceAs (MeasurableSpace (horizontalInterval x k → ℝ))
  | inr i => exact inferInstanceAs (MeasurableSpace ℝ)

end PathLaws.StationaryOCY

end
