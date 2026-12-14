module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Topology.Instances.Real.Lemmas
public import KPZDirectedLandscape.Frozen.Defs.Field

/-! Landscape campaign frozen definition (D-K2). -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped Topology

namespace KPZDirectedLandscape

/-- The law of a continuous field in the weak probability topology
(landscape.tex lines 126–129). -/
abbrev FieldLaw := ProbabilityMeasure Field

end KPZDirectedLandscape

end
