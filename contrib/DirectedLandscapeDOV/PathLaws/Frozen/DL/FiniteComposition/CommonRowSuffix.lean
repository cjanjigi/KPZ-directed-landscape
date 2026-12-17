module

public import PathLaws.Frozen.DL.FiniteLastPassage.RowProfiles

@[expose] public section

namespace PathLaws.DL

def commonRowSuffix {a b : ℕ} (f : RowProfiles (a + b)) : RowProfiles b :=
  fun j => f ⟨a + j.val, by omega⟩

end PathLaws.DL

end
