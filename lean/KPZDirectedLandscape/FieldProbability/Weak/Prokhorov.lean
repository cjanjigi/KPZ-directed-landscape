module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Measure.Tight
public import Mathlib.Topology.MetricSpace.Polish

import Mathlib.MeasureTheory.Measure.Prokhorov

/-! Prokhorov's compact-closure criterion for probability laws on a Polish space. -/

public section

open MeasureTheory Set

namespace KPZDirectedLandscape.FieldProbability

/-- Tightness is equivalent to compactness of the weak closure on a Polish space. -/
theorem isTightMeasureSet_iff_isCompact_probabilityClosure {X : Type*}
    [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    (S : Set (ProbabilityMeasure X)) :
    IsTightMeasureSet ((fun μ : ProbabilityMeasure X => (μ : Measure X)) '' S) ↔
      IsCompact (closure S) := by
  constructor
  · exact isCompact_closure_of_isTightMeasureSet
  · -- The upgraded metric projects definitionally to the given topology.
    let := TopologicalSpace.upgradeIsCompletelyMetrizable X
    exact isTightMeasureSet_of_isCompact_closure

end KPZDirectedLandscape.FieldProbability
