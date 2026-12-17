module

public import PathLaws.Frozen.KH.Queues.PositiveTemperature
public import PathLaws.Frozen.KH.Queues.QueueInput
public import PathLaws.Frozen.KH.Queues.Q

@[expose] public section


namespace PathLaws.Queues

noncomputable def r (β : PositiveTemperature) (p : QueueInput β) (y : ℝ) : ℝ :=
  p.1.1 y + q β p 0 - q β p y

end PathLaws.Queues

end
