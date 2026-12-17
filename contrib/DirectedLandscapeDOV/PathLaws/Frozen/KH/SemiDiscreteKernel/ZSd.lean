module

public import PathLaws.Frozen.KH.SemiDiscreteKernel.Environment
public import PathLaws.Frozen.KH.SemiDiscreteKernel.InverseTemperature
public import PathLaws.Frozen.KH.SemiDiscreteKernel.LevelInterval
public import PathLaws.Frozen.KH.SemiDiscreteKernel.OrderedEndpoints
public import PathLaws.Frozen.KH.SemiDiscreteKernel.Simplex
public import PathLaws.Frozen.KH.SemiDiscreteKernel.SimplexWeight
public import PathLaws.Frozen.KH.SemiDiscreteKernel.IntegrableOnSimplexWeight
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

@[expose] public section

open MeasureTheory Set

namespace PathLaws.Polymer.SemiDiscrete

noncomputable def zSd (B : Environment) (β : InverseTemperature) (mn : LevelInterval)
    (xy : OrderedEndpoints) :
    {z : ℝ //
      IntegrableOn
        (simplexWeight B β mn.1.1 (mn.1.2 - mn.1.1).toNat xy.1.1 xy.1.2)
        (simplex (mn.1.2 - mn.1.1).toNat xy.1.1 xy.1.2) volume ∧
      z = ∫ w in simplex (mn.1.2 - mn.1.1).toNat xy.1.1 xy.1.2,
        simplexWeight B β mn.1.1 (mn.1.2 - mn.1.1).toNat xy.1.1 xy.1.2 w} :=
  ⟨_, integrableOn_simplexWeight B β _ _ _ _, rfl⟩

end PathLaws.Polymer.SemiDiscrete

end
