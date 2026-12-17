module

public import Mathlib.Topology.Instances.Real.Lemmas

@[expose] public section

open Set

namespace PathLaws.Polymer.SemiDiscrete

abbrev LevelInterval := {mn : ℤ × ℤ // mn.1 ≤ mn.2}

end PathLaws.Polymer.SemiDiscrete

end
