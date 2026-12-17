module

public import Mathlib.Probability.BrownianMotion.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace PathLaws

def IsTwoSidedBrownianReal {Ω : Type*} [MeasurableSpace Ω]
    (B : Ω → C(ℝ, ℝ)) (P : Measure Ω) : Prop :=
  IsBrownianReal (fun t ω => B ω (t : ℝ)) P ∧
  IsBrownianReal (fun t ω => B ω (-(t : ℝ))) P ∧
  IndepFun
    (fun ω (t : ℝ≥0) => B ω (t : ℝ))
    (fun ω (t : ℝ≥0) => B ω (-(t : ℝ))) P

end PathLaws

end
