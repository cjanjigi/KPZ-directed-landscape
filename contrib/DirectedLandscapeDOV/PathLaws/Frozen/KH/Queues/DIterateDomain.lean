module

public import PathLaws.Frozen.KH.Queues.PositiveTemperature
public import PathLaws.Frozen.KH.Queues.PinnedPath
public import PathLaws.Frozen.KH.Queues.IsDIterate
public import PathLaws.Frozen.KH.Queues.PinnedPathCoeFun

@[expose] public section


namespace PathLaws.Queues

def d_iterate_domain (β : PositiveTemperature) (n : ℕ)
    (Y : Fin (n + 1) → PinnedPath) : Prop := ∃ η : PinnedPath, is_d_iterate β n Y η

end PathLaws.Queues

end
