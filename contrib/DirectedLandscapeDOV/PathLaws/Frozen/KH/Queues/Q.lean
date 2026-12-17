module

public import PathLaws.Frozen.KH.Queues.PositiveTemperature
public import PathLaws.Frozen.KH.Queues.QueueInput
public import PathLaws.Frozen.KH.Queues.QueueIntegral
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section


namespace PathLaws.Queues

noncomputable def q (β : PositiveTemperature) (p : QueueInput β) (y : ℝ) : ℝ :=
  β.1⁻¹ * Real.log (queueIntegral β p y)

end PathLaws.Queues

end
