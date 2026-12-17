module

public import PathLaws.Frozen.KH.Queues.PinnedPath
public import PathLaws.Frozen.KH.Queues.PinnedPathCoeFun

@[expose] public section


namespace PathLaws.Queues

def pathPrefix {n : ℕ} (Y : Fin n → PinnedPath) (i : Fin n) :
    Fin (i.1 + 1) → PinnedPath :=
  fun j => Y ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.succ_le_of_lt i.2)⟩

end PathLaws.Queues

end
