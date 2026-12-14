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

/-- Simultaneous translations of both endpoints (landscape.tex line 181). -/
def shiftField (a b : ℝ) (K : Field) : Field :=
  K.comp ⟨fun z => ⟨(z.1.1 + a, z.1.2.1 + b, z.1.2.2.1 + a, z.1.2.2.2 + b),
    add_lt_add_left z.2 b⟩, by fun_prop⟩

end KPZDirectedLandscape

end
