module

public import PathLaws.Frozen.KH.Queues.PinnedPath
public import PathLaws.Frozen.KH.Queues.PinnedPathCoeFun
public import Mathlib.Topology.Instances.EReal.Lemmas
public import Mathlib.Topology.Order.LiminfLimsup

@[expose] public section

open Filter

namespace PathLaws.Queues

def queue_domain (B Y : PinnedPath) : Prop :=
  (0 : EReal) < liminf (fun x : ℝ => (((Y x - B x) / x : ℝ) : EReal)) atBot

end PathLaws.Queues

end
