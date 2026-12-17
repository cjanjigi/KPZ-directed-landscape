module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace

@[expose] public section


namespace PathLaws.Queues

abbrev PinnedPath := {f : C(ℝ, ℝ) // f 0 = 0}

end PathLaws.Queues

end
