module

public import PathLaws.Frozen.KH.Queues.PositiveTemperature
public import PathLaws.Frozen.KH.Queues.PinnedPath
public import PathLaws.Frozen.KH.Queues.QueueKernel
public import PathLaws.Frozen.KH.Queues.QueueWeight
public import PathLaws.Frozen.KH.Queues.PinnedPathCoeFun
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

@[expose] public section

open MeasureTheory

namespace PathLaws.Queues

def queue_integrals (β : PositiveTemperature) (B Y : PinnedPath) : Prop :=
  ∀ y : ℝ,
    (IntegrableOn (queueKernel β B Y y) (Set.Iic y) ∧
      0 < ∫ x in Set.Iic y, queueKernel β B Y y x) ∧
    (IntegrableOn (queueWeight β B Y) (Set.Iic y) ∧
      0 < ∫ x in Set.Iic y, queueWeight β B Y x)

end PathLaws.Queues

end
