module

public import Mathlib
public import PathLaws.Frozen.KM.OCYEnsemble.TodaState
public import PathLaws.Frozen.KM.OCYEnsemble.TriangleCoordinates
public import PathLaws.Frozen.KM.OCYEnsemble.TriangleEntry

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ContDiff

namespace PathLaws.Polymer.OCY

noncomputable def whittakerEnergy (N : ℕ) (x : TodaState N)
    (u : TriangleCoordinates N) : ℝ :=
  ∑ k : Fin N, ∑ i : Fin (k.1 + 1),
    (Real.exp (u ⟨k, i⟩ - triangleEntry N x u k.succ i.castSucc) +
      Real.exp (triangleEntry N x u k.succ i.succ - u ⟨k, i⟩))

end PathLaws.Polymer.OCY

end
