module

public import PathLaws.Frozen.DL.FiniteLastPassage.RowProfiles

@[expose] public section

namespace PathLaws.DL

def prefixRows {a b : ℕ} (f : RowProfiles (a + b)) : RowProfiles a :=
  fun j => f ⟨j.val, by omega⟩

end PathLaws.DL

end
