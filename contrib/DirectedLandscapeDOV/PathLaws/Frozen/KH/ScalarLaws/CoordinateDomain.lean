module

public import Mathlib.Basic.Real.Basic

@[expose] public section

open Set

namespace PathLaws

def coordinateDomain {ι : Type*} (U : ι → Set ℝ) : Set (ι → ℝ) :=
  {x | ∀ i, x i ∈ U i}

end PathLaws

end
