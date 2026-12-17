module

public import PathLaws.Frozen.KH.Queues.PositiveTemperature
public import PathLaws.Frozen.KH.Queues.QueueInput
public import PathLaws.Frozen.KH.Queues.Q

@[expose] public section


namespace PathLaws.Queues

noncomputable def d (β : PositiveTemperature) (p : QueueInput β) (y : ℝ) : ℝ :=
  p.1.2 y + q β p y - q β p 0

end PathLaws.Queues

end
