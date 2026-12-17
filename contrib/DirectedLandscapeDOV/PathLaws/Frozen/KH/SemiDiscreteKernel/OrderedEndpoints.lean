module

public import Mathlib.Topology.Instances.Real.Lemmas

@[expose] public section

open Set

namespace PathLaws.Polymer.SemiDiscrete

abbrev OrderedEndpoints := {xy : ℝ × ℝ // xy.1 ≤ xy.2}

end PathLaws.Polymer.SemiDiscrete

end
