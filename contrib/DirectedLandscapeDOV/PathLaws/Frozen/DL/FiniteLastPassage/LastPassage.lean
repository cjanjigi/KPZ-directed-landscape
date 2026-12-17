module

public import PathLaws.Frozen.DL.FiniteLastPassage.PathLength

@[expose] public section

namespace PathLaws.DL

noncomputable def lastPassage {k : ℕ} (f : RowProfiles k) (xy : TimeInterval) : ℝ :=
  sSup (Set.range (pathLength f xy))

end PathLaws.DL

end
