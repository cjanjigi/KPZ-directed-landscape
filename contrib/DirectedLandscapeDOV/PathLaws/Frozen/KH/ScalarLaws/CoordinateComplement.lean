module

public import Mathlib.Basic.Real.Basic

@[expose] public section

open Set

namespace PathLaws

def coordinateComplement {E : Type*} {n : ℕ} (j : Fin n)
    (z : E × (Fin n → ℝ)) : E × ({i : Fin n // i ≠ j} → ℝ) :=
  (z.1, fun i => z.2 i)

end PathLaws

end
