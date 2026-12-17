module

public import PathLaws.Frozen.KH.Queues.PositiveTemperature
public import PathLaws.Frozen.KH.Queues.PinnedPath
public import PathLaws.Frozen.KH.Queues.SimplexIntegrals
public import PathLaws.Frozen.KH.Queues.PinnedPathCoeFun

@[expose] public section


namespace PathLaws.Queues

abbrev SimplexInput (β : PositiveTemperature) (n : ℕ) :=
  {Y : Fin (n + 1) → PinnedPath // simplex_integrals β Y}

end PathLaws.Queues

end
