module

public import PathLaws.Frozen.KH.Queues.PositiveTemperature
public import PathLaws.Frozen.KH.Queues.PinnedPath
public import PathLaws.Frozen.KH.Queues.QueueInput
public import PathLaws.Frozen.KH.Queues.D
public import PathLaws.Frozen.KH.Queues.PinnedPathCoeFun

@[expose] public section


namespace PathLaws.Queues

def is_d (β : PositiveTemperature) (B Y D : PinnedPath) : Prop :=
  ∃ p : QueueInput β, p.1 = (B, Y) ∧ ∀ y : ℝ, D y = d β p y

end PathLaws.Queues

end
