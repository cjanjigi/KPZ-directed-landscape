module

public import PathLaws.Frozen.DL.FiniteLastPassage.Path
public import PathLaws.Frozen.DL.FiniteLastPassage.JumpSimplex
public import PathLaws.Frozen.DL.FiniteLastPassage.RowLevel

@[expose] public section

namespace PathLaws.DL

def HasJumpTimes {k : ℕ} {ℓ : ℤ} {xy : TimeInterval}
    (π : Path k ℓ xy) (t : jumpSimplex k xy) : Prop :=
  ∀ j : Fin k, ∀ s : Set.Icc xy.val.1 xy.val.2,
    (s.val < t.val j → rowLevel ℓ j.castSucc ≤ π.val s) ∧
      (t.val j ≤ s.val → π.val s ≤ rowLevel ℓ j.succ)

end PathLaws.DL

end
