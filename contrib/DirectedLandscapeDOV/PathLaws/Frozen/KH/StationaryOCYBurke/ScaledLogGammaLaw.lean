module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Distributions.Gamma
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.HasLaw
public import Mathlib.Topology.Instances.ENNReal.Lemmas
public import PathLaws.Frozen.KH.StationaryOCYBurke.PositiveReal

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace PathLaws.StationaryOCY

noncomputable def scaledLogGammaLaw (β : PositiveReal) : Measure ℝ :=
  ((gammaMeasure β.val⁻¹ (β.val ^ 2)⁻¹).comap (Subtype.val : PositiveReal → ℝ)).map
    (fun g => β.val⁻¹ * Real.log g.val)

end PathLaws.StationaryOCY

end
