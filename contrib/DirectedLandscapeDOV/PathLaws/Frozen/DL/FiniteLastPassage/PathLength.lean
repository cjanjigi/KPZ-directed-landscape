module

public import PathLaws.Frozen.DL.FiniteLastPassage.RowProfiles
public import PathLaws.Frozen.DL.FiniteLastPassage.JumpSimplex
public import PathLaws.Frozen.KH.PoissonSimplex.WithEndpoints

@[expose] public section

open scoped BigOperators

namespace PathLaws.DL

noncomputable def pathLength {k : ℕ} (f : RowProfiles k) (xy : TimeInterval)
    (t : jumpSimplex k xy) : ℝ :=
  ∑ j : Fin (k + 1),
    (f j (PathLaws.Simplex.withEndpoints k xy.val.1 xy.val.2 t.val j.succ) -
      f j (PathLaws.Simplex.withEndpoints k xy.val.1 xy.val.2 t.val j.castSucc))

end PathLaws.DL

end
