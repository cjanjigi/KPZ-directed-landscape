module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Topology.Instances.Real.Lemmas
public import KPZDirectedLandscape.Frozen.Defs.Field
public import KPZDirectedLandscape.Frozen.Defs.FieldLaw
public import KPZDirectedLandscape.Frozen.Defs.RestrictSlab

/-! Landscape campaign frozen definition (D-K2). -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped Topology

namespace KPZDirectedLandscape

/-- Independence of the whole fields in slabs with disjoint interiors
(landscape.tex lines 181–185). -/
def slab_independent (μ : FieldLaw) : Prop :=
  ∀ (k : ℕ) (s t : Fin k → ℝ), (∀ i, s i < t i) →
    Pairwise (fun i j => Disjoint (Ioo (s i) (t i)) (Ioo (s j) (t j))) →
    iIndepFun (fun i K => restrictSlab (s i) (t i) K) (μ : Measure Field)

end KPZDirectedLandscape

end
