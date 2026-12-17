module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Distributions.Gamma
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.HasLaw
public import Mathlib.Topology.Instances.ENNReal.Lemmas
public import PathLaws.Frozen.KH.StationaryOCYBurke.DownRightPath
public import PathLaws.Frozen.KH.StationaryOCYBurke.HorizontalAlong
public import PathLaws.Frozen.KH.StationaryOCYBurke.HorizontalInterval
public import PathLaws.Frozen.KH.StationaryOCYBurke.L
public import PathLaws.Frozen.KH.StationaryOCYBurke.LastPassageModel

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace PathLaws.StationaryOCY

noncomputable def lppHorizontal {n : ℕ+} (M : LastPassageModel n.val)
    (x : DownRightPath n) (k : Fin (n.val + 1)) : horizontalInterval x k → ℝ :=
  horizontalAlong (fun k u => L M u k) x k

end PathLaws.StationaryOCY

end
