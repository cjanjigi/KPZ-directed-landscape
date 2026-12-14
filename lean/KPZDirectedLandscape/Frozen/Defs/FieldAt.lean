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

/-- The spatial evaluation of a field between two fixed times (landscape.tex line 176). -/
def fieldAt (K : Field) (s t : ℝ) (hst : s < t) (x y : ℝ) : ℝ :=
  K ⟨(x, s, y, t), hst⟩

end KPZDirectedLandscape

end
