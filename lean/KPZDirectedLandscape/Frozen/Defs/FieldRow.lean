module

public import Mathlib.Data.PNat.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import KPZDirectedLandscape.Frozen.Defs.Field

/-! Landscape campaign frozen definition (D-K2). -/

@[expose] public section

open MeasureTheory Set

namespace KPZDirectedLandscape

/-- The spatial profile at fixed start and times (landscape.tex lines 136–139 and 176–179). -/
def fieldRow (s t : ℝ) (hst : s < t) (x : ℝ) (K : Field) : C(ℝ, ℝ) :=
  K.comp ⟨fun y => ⟨(x, s, y, t), hst⟩, by fun_prop⟩

end KPZDirectedLandscape

end
