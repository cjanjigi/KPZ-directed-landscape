module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Topology.Instances.Real.Lemmas
public import KPZDirectedLandscape.Frozen.Defs.R4up

/-! Landscape campaign frozen definition (D-K2). -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped Topology

namespace KPZDirectedLandscape

/-- Points of the field with both times in a closed slab (landscape.tex lines 181–185). -/
abbrev SlabPoints (s t : ℝ) := {z : R4up // s ≤ z.1.2.1 ∧ z.1.2.2.2 ≤ t}

end KPZDirectedLandscape

end
