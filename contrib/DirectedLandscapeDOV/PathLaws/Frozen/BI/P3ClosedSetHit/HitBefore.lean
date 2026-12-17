module

public import Mathlib.Basic.NNReal.Basic

@[expose] public section

open scoped NNReal

namespace PathLaws

def hitBefore {Ω : Type*} {E : Type*} (X : ℝ≥0 → Ω → E) (S : Set E) (v : ℝ≥0) : Set Ω :=
  {ω | ∃ u < v, X u ω ∈ S}

end PathLaws

end
