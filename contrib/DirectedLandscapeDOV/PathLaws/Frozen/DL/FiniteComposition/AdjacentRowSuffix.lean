module

public import PathLaws.Frozen.DL.FiniteLastPassage.RowProfiles

@[expose] public section

namespace PathLaws.DL

def adjacentRowSuffix {a b : ℕ} (f : RowProfiles (a + b + 1)) : RowProfiles b :=
  fun j => f ⟨a + 1 + j.val, by omega⟩

end PathLaws.DL

end
