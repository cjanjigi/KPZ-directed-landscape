module

public import PathLaws.Frozen.KH.Queues.PinnedPath
public import PathLaws.Frozen.KH.Queues.QueueDomainCondition
public import PathLaws.Frozen.KH.Queues.PinnedPathCoeFun

@[expose] public section


namespace PathLaws.Queues

abbrev QueueDomain := {p : PinnedPath × PinnedPath // queue_domain p.1 p.2}

end PathLaws.Queues

end
