module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Topology.Instances.Real.Lemmas

/-! The continuous passage field and its structural properties
(landscape.tex lines 126–129 and 176–185). -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped Topology

namespace KPZDirectedLandscape

/-- Space-time pairs with strictly increasing times (landscape.tex lines 126–129). -/
abbrev R4up := {z : ℝ × ℝ × ℝ × ℝ // z.2.1 < z.2.2.2}

/-- Continuous fields with Mathlib's compact-open topology and associated Borel σ-algebra
(landscape.tex lines 126–129 and 176). -/
abbrev Field := C(R4up, ℝ)

/-- The law of a continuous field in the weak probability topology
(landscape.tex lines 126–129). -/
abbrev FieldLaw := ProbabilityMeasure Field

/-- The spatial evaluation of a field between two fixed times (landscape.tex line 176). -/
def fieldAt (K : Field) (s t : ℝ) (hst : s < t) (x y : ℝ) : ℝ :=
  K ⟨(x, s, y, t), hst⟩

/-- Simultaneous translations of both endpoints (landscape.tex line 181). -/
def shiftField (a b : ℝ) (K : Field) : Field :=
  K.comp ⟨fun z => ⟨(z.1.1 + a, z.1.2.1 + b, z.1.2.2.1 + a, z.1.2.2.2 + b),
    add_lt_add_left z.2 b⟩, by fun_prop⟩

/-- Points of the field with both times in a closed slab (landscape.tex lines 181–185). -/
abbrev SlabPoints (s t : ℝ) := {z : R4up // s ≤ z.1.2.1 ∧ z.1.2.2.2 ≤ t}

/-- The whole continuous restriction to a time slab (landscape.tex lines 181–185). -/
def restrictSlab (s t : ℝ) (K : Field) : C(SlabPoints s t, ℝ) :=
  K.comp ⟨Subtype.val, continuous_subtype_val⟩

/-- Independence of the whole fields in slabs with disjoint interiors
(landscape.tex lines 181–185). -/
def slab_independent (μ : FieldLaw) : Prop :=
  ∀ (k : ℕ) (s t : Fin k → ℝ), (∀ i, s i < t i) →
    Pairwise (fun i j => Disjoint (Ioo (s i) (t i)) (Ioo (s j) (t j))) →
    iIndepFun (fun i K => restrictSlab (s i) (t i) K) (μ : Measure Field)

/-- Independence of the two-time spatial slices on disjoint closed intervals
(landscape.tex lines 221–229, 741, and Dauvergne–Zhang Definition 2.1(I)). -/
def increment_independent (μ : FieldLaw) : Prop :=
  ∀ (k : ℕ) (s t : Fin k → ℝ) (hst : ∀ i, s i < t i),
    Pairwise (fun i j => Disjoint (Icc (s i) (t i)) (Icc (s j) (t j))) →
    iIndepFun (β := fun _ => C(ℝ × ℝ, ℝ))
      (fun i K => K.comp ⟨fun z => ⟨(z.1, s i, z.2, t i), hst i⟩, by fun_prop⟩)
      (μ : Measure Field)

/-- Almost-sure metric composition, with a finite supremum and one event for all arguments
(landscape.tex lines 182–184). -/
def metric_composition (μ : FieldLaw) : Prop :=
  ∀ᵐ K ∂(μ : Measure Field), ∀ (s u t x y : ℝ) (hsu : s < u) (hut : u < t),
    IsLUB (range fun z => fieldAt K s u hsu x z + fieldAt K u t hut z y)
      (fieldAt K s t (hsu.trans hut) x y)

end KPZDirectedLandscape
