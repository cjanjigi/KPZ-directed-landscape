module

public import PathLaws.Frozen.BI.P7OccupationExponential.OccupationTimeMeasure
public import Mathlib.Topology.ContinuousMap.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

@[expose] public section

namespace PathLaws

open MeasureTheory Set
open scoped NNReal ENNReal

noncomputable def driftCorrectedProcess
    {Ω E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {T : ℝ≥0} (B : Iic T → Ω → E) (U : Ω → C(Iic T, E)) :
    Iic T → Ω → E :=
  fun u ω => B u ω - ∫ v : Iic T in {v | v ≤ u}, U ω v ∂occupationTimeMeasure T

end PathLaws

end
