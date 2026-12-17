module

public import PathLaws.Frozen.DL.FiniteLastPassage.RowProfiles

@[expose] public section

namespace PathLaws.DL

noncomputable def gap {k : ℕ} (f : RowProfiles k) (j : Fin k) (s : ℝ) : ℝ :=
  f j.succ s - f j.castSucc s

end PathLaws.DL

end
