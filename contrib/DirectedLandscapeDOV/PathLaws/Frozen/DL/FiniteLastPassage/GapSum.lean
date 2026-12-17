module

public import PathLaws.Frozen.DL.FiniteLastPassage.Gap
public import PathLaws.Frozen.DL.FiniteLastPassage.JumpSimplex

@[expose] public section

open scoped BigOperators

namespace PathLaws.DL

noncomputable def gapSum {k : ℕ} (f : RowProfiles k) {xy : TimeInterval}
    (t : jumpSimplex k xy) : ℝ :=
  ∑ j : Fin k, gap f j (t.val j)

end PathLaws.DL

end
