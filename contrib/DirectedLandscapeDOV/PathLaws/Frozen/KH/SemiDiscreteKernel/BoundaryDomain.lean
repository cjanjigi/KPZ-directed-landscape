module

public import PathLaws.Frozen.KH.SemiDiscreteKernel.Environment
public import PathLaws.Frozen.KH.SemiDiscreteKernel.InverseTemperature
public import PathLaws.Frozen.KH.SemiDiscreteKernel.BoundaryWeight
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

@[expose] public section

open MeasureTheory Set

namespace PathLaws.Polymer.SemiDiscrete

def boundary_domain (B : Environment) (β : InverseTemperature) (n : ℤ)
    (f : ℝ → ℝ) (y : ℝ) : Prop :=
  -1 ≤ n ∧ ∀ hn : 0 ≤ n,
    Integrable (boundaryWeight B β n hn f y)
      (volume.comap (Subtype.val : Set.Iic y → ℝ))

end PathLaws.Polymer.SemiDiscrete

end
