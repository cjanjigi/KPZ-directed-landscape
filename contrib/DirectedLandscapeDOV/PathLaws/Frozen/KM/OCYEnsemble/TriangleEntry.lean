module

public import Mathlib
public import PathLaws.Frozen.KM.OCYEnsemble.TodaState
public import PathLaws.Frozen.KM.OCYEnsemble.TriangleCoordinates

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ContDiff

namespace PathLaws.Polymer.OCY

def triangleEntry (N : ℕ) (x : TodaState N) (u : TriangleCoordinates N)
    (k : Fin (N + 1)) (i : Fin (k.1 + 1)) : ℝ :=
  if h : k.1 < N then u ⟨⟨k.1, h⟩, i⟩ else x ⟨i.1, by omega⟩

end PathLaws.Polymer.OCY

end
