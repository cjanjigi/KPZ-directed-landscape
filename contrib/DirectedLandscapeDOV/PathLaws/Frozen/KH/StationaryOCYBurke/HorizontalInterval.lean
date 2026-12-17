module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Distributions.Gamma
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.HasLaw
public import Mathlib.Topology.Instances.ENNReal.Lemmas
public import PathLaws.Frozen.KH.StationaryOCYBurke.DownRightPath

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace PathLaws.StationaryOCY

def horizontalInterval {n : ℕ+} (x : DownRightPath n) (k : Fin (n.val + 1)) : Set ℝ≥0 :=
  if hk : 0 < k.val ∧ k.val < n.val then
    {s | s.val ≤ x.val ⟨k.val - 1, by omega⟩ - x.val ⟨k.val, hk.2⟩}
  else univ

end PathLaws.StationaryOCY

end
