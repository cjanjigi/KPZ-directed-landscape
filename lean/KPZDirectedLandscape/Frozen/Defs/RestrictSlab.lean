module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Topology.Instances.Real.Lemmas
public import KPZDirectedLandscape.Frozen.Defs.Field
public import KPZDirectedLandscape.Frozen.Defs.SlabPoints

/-! Landscape campaign frozen definition (D-K2). -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped Topology

namespace KPZDirectedLandscape

/-- The whole continuous restriction to a time slab (landscape.tex lines 181–185). -/
def restrictSlab (s t : ℝ) (K : Field) : C(SlabPoints s t, ℝ) :=
  K.comp ⟨Subtype.val, continuous_subtype_val⟩

end KPZDirectedLandscape

end
