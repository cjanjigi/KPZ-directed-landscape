module

public import Mathlib.Basic.NNReal.Basic
public import Mathlib.Data.Fintype.BigOperators

@[expose] public section

open scoped NNReal

namespace PathLaws

def pairOccupationPotential {ι : Type*} (V : ℝ → ℝ≥0) (edges : Finset (ι × ι))
    (x : ι → ℝ) : ℝ≥0 :=
  ∑ e ∈ edges, V (x e.2 - x e.1)

end PathLaws

end
