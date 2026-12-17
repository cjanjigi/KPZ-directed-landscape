module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace

@[expose] public section

open Set

namespace PathLaws.Polymer.SemiDiscrete

abbrev Environment := ℤ → C(ℝ, ℝ)

end PathLaws.Polymer.SemiDiscrete

end
