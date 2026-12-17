module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.Topology.ContinuousMap.Algebra
public import Mathlib.Analysis.Real.Sqrt

@[expose] public section

namespace PathLaws

open MeasureTheory
open scoped NNReal

noncomputable def scaledPathLaw
    (v : ℝ≥0) (W : ProbabilityMeasure C(ℝ≥0, ℝ)) :
    ProbabilityMeasure C(ℝ≥0, ℝ) :=
  W.map (fun w => Real.sqrt (v : ℝ) • w)

end PathLaws

end
