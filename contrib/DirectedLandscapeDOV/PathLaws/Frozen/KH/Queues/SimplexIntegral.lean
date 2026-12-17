module

public import PathLaws.Frozen.KH.Queues.PositiveTemperature
public import PathLaws.Frozen.KH.Queues.OrderedSimplex
public import PathLaws.Frozen.KH.Queues.SimplexWeight
public import PathLaws.Frozen.KH.Queues.SimplexInput
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

@[expose] public section


namespace PathLaws.Queues

noncomputable def simplexIntegral (β : PositiveTemperature) {n : ℕ} (Y : SimplexInput β n)
    (y : ℝ) : ℝ := ∫ x in orderedSimplex n y, simplexWeight β Y.1 x

end PathLaws.Queues

end
