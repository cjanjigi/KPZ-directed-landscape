module

public import PathLaws.Frozen.KH.Queues.PositiveTemperature
public import PathLaws.Frozen.KH.Queues.PinnedPath
public import PathLaws.Frozen.KH.Queues.IsD
public import PathLaws.Frozen.KH.Queues.PinnedPathCoeFun

@[expose] public section


namespace PathLaws.Queues

def is_d_iterate (β : PositiveTemperature) :
    (n : ℕ) → (Fin (n + 1) → PinnedPath) → PinnedPath → Prop
  | 0, Y, η => η = Y 0
  | n + 1, Y, η => ∃ Z : PinnedPath,
      is_d_iterate β n (fun i => Y i.succ) Z ∧ is_d β (Y 0) Z η

end PathLaws.Queues

end
