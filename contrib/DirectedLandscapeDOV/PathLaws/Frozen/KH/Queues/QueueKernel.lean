module

public import PathLaws.Frozen.KH.Queues.PositiveTemperature
public import PathLaws.Frozen.KH.Queues.PinnedPath
public import PathLaws.Frozen.KH.Queues.Increment
public import PathLaws.Frozen.KH.Queues.PinnedPathCoeFun
public import Mathlib.Analysis.SpecialFunctions.Exp

@[expose] public section


namespace PathLaws.Queues

noncomputable def queueKernel (β : PositiveTemperature) (B Y : PinnedPath) (y x : ℝ) : ℝ :=
  Real.exp (β.1 * (increment B x y - increment Y x y))

end PathLaws.Queues

end
