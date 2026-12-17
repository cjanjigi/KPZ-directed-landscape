module

public import PathLaws.Frozen.KH.Queues.PositiveTemperature
public import PathLaws.Frozen.KH.Queues.PinnedPath
public import PathLaws.Frozen.KH.Queues.QueueDomainCondition
public import PathLaws.Frozen.KH.Queues.QueueIntegrals
public import PathLaws.Frozen.KH.Queues.PinnedPathCoeFun

@[expose] public section


namespace PathLaws.Queues

abbrev QueueInput (β : PositiveTemperature) :=
  {p : PinnedPath × PinnedPath // queue_domain p.1 p.2 ∧ queue_integrals β p.1 p.2}

end PathLaws.Queues

end
