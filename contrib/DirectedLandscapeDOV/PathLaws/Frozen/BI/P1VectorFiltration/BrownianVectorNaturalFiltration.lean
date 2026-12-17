module

public import PathLaws.Frozen.BI.P1VectorFiltration.BrownianVectorEval
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.Probability.Process.Filtration

@[expose] public section

open MeasureTheory
open scoped NNReal

namespace PathLaws

def brownianVectorNaturalFiltration {ι : Type*} [Fintype ι] :
    Filtration ℝ≥0
      (inferInstance : MeasurableSpace (ι → C(ℝ≥0, ℝ))) :=
  Filtration.natural (brownianVectorEval (ι := ι)) (fun u => by
    change StronglyMeasurable
      (fun w : ι → C(ℝ≥0, ℝ) =>
        WithLp.toLp 2 (fun i => w i u))
    apply Measurable.stronglyMeasurable
    exact (WithLp.measurable_toLp 2 (ι → ℝ)).comp
      (Measurable.of_eval fun i =>
        (ContinuousMap.measurable_eval u).comp
          (measurable_pi_apply i)))

end PathLaws

end
