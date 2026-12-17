module

public import Mathlib

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ContDiff

namespace PathLaws.Polymer.OCY

def transformWord (N : ℕ) : List (Fin N) :=
  (List.finRange N).flatMap fun k =>
    ((List.finRange (k.1 + 1)).reverse).map fun i =>
      ⟨i.1, lt_of_lt_of_le i.2 (Nat.succ_le_of_lt k.2)⟩

end PathLaws.Polymer.OCY

end
