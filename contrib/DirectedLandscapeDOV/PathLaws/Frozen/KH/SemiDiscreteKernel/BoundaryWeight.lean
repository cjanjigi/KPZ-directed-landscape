module

public import PathLaws.Frozen.KH.SemiDiscreteKernel.Environment
public import PathLaws.Frozen.KH.SemiDiscreteKernel.InverseTemperature
public import PathLaws.Frozen.KH.SemiDiscreteKernel.ZSd

@[expose] public section

open Set

namespace PathLaws.Polymer.SemiDiscrete

noncomputable def boundaryWeight (B : Environment) (β : InverseTemperature) (n : ℤ)
    (hn : 0 ≤ n) (f : ℝ → ℝ) (y : ℝ) (x : Set.Iic y) : ℝ :=
  f x.1 * (zSd B β ⟨(0, n), hn⟩ ⟨(x.1, y), x.2⟩).1

end PathLaws.Polymer.SemiDiscrete

end
