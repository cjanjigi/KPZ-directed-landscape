module

public import PathLaws.Frozen.KH.Queues.PositiveTemperature
public import PathLaws.Frozen.KH.Queues.QueueWeight
public import PathLaws.Frozen.KH.Queues.QueueInput
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

@[expose] public section


namespace PathLaws.Queues

noncomputable def queueWeightIntegral (β : PositiveTemperature) (p : QueueInput β) (y : ℝ) : ℝ :=
  ∫ x in Set.Iic y, queueWeight β p.1.1 p.1.2 x

end PathLaws.Queues

end
