module

public import Mathlib.Data.Int.Basic

@[expose] public section

namespace PathLaws.DL

def rowLevel {k : ℕ} (ℓ : ℤ) (j : Fin (k + 1)) : ℤ :=
  ℓ - (j.val : ℤ)

end PathLaws.DL

end
