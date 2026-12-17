module

public import Mathlib.Data.Fin.Tuple.Basic

@[expose] public section

universe u

namespace PathLaws.Simplex

def withEndpoints {α : Type u} (k : ℕ) (x y : α) (v : Fin k → α) :
    Fin (k + 2) → α :=
  Fin.cons x (Fin.snoc v y)

end PathLaws.Simplex

end
