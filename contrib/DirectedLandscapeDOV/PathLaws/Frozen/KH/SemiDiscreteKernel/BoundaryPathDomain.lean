module

public import PathLaws.Frozen.KH.SemiDiscreteKernel.Environment
public import PathLaws.Frozen.KH.SemiDiscreteKernel.InverseTemperature
public import PathLaws.Frozen.KH.SemiDiscreteKernel.BoundaryDomain

@[expose] public section

open Set

namespace PathLaws.Polymer.SemiDiscrete

def boundary_path_domain (B : Environment) (β : InverseTemperature) (n : ℤ)
    (f : ℝ → ℝ) : Prop :=
  ∀ y : ℝ, boundary_domain B β n f y

end PathLaws.Polymer.SemiDiscrete

end
