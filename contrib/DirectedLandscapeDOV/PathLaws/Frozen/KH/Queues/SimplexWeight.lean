module

public import PathLaws.Frozen.KH.Queues.PositiveTemperature
public import PathLaws.Frozen.KH.Queues.PinnedPath
public import PathLaws.Frozen.KH.Queues.PinnedPathCoeFun
public import Mathlib.Analysis.SpecialFunctions.Exp

@[expose] public section


namespace PathLaws.Queues

noncomputable def simplexWeight (β : PositiveTemperature) {n : ℕ}
    (Y : Fin (n + 1) → PinnedPath) (x : Fin n → ℝ) : ℝ :=
  Finset.prod Finset.univ
    (fun i : Fin n => Real.exp (β.1 * (Y i.succ (x i) - Y i.castSucc (x i))))

end PathLaws.Queues

end
