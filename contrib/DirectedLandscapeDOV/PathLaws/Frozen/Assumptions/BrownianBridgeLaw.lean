module

public import PathLaws.Frozen.Assumptions.BrownianBridgePath
public import PathLaws.Brownian.BridgeMeasurability
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.BrownianMotion.Basic

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace PathLaws

noncomputable def brownianBridgeLaw :
    ∀ {s t : ℝ}, s < t → ℝ → ℝ → ProbabilityMeasure C(ℝ≥0, ℝ) →
      ProbabilityMeasure C(↥(Set.Icc s t), ℝ) :=
  fun h y x W => W.map (brownianBridgePath h y x)

end PathLaws
