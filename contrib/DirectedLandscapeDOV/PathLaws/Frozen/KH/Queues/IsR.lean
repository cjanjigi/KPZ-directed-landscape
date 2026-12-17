module

public import PathLaws.Frozen.KH.Queues.PositiveTemperature
public import PathLaws.Frozen.KH.Queues.PinnedPath
public import PathLaws.Frozen.KH.Queues.QueueInput
public import PathLaws.Frozen.KH.Queues.R
public import PathLaws.Frozen.KH.Queues.PinnedPathCoeFun

@[expose] public section


namespace PathLaws.Queues

def is_r (β : PositiveTemperature) (B Y R : PinnedPath) : Prop :=
  ∃ p : QueueInput β, p.1 = (B, Y) ∧ ∀ y : ℝ, R y = r β p y

end PathLaws.Queues

end
