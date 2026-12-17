module

public import PathLaws.Frozen.KH.Queues.PositiveTemperature
public import PathLaws.Frozen.KH.Queues.PinnedPath
public import PathLaws.Frozen.KH.Queues.PinnedPathCoeFun
public import Mathlib.Analysis.SpecialFunctions.Exp

@[expose] public section


namespace PathLaws.Queues

noncomputable def queueWeight (β : PositiveTemperature) (B Y : PinnedPath) (x : ℝ) : ℝ :=
  Real.exp (β.1 * (Y x - B x))

end PathLaws.Queues

end
