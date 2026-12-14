module

public import KPZDirectedLandscape.Defs.Field
public import KPZDirectedLandscape.Defs.Fredholm
public import KPZDirectedLandscape.Frozen.Defs.FieldRow
public import KPZDirectedLandscape.Frozen.Defs.FieldColumn
public import KPZDirectedLandscape.Frozen.Defs.EvolveWedge
public import KPZDirectedLandscape.Frozen.Defs.EvolveWedgeProfile
import Mathlib.Topology.Order.Lattice

/-! Supporting theorems for the DirectedLaw definitions. -/

public section

open MeasureTheory Set

namespace KPZDirectedLandscape

/-- A fixed-start profile depends continuously on the field. -/
theorem continuous_fieldRow (s t : ℝ) (hst : s < t) (x : ℝ) :
    Continuous (fieldRow s t hst x) :=
  ContinuousMap.continuous_precomp _

/-- A fixed-destination profile depends continuously on the field. -/
theorem continuous_fieldColumn (s t : ℝ) (hst : s < t) (y : ℝ) :
    Continuous (fieldColumn s t hst y) :=
  ContinuousMap.continuous_precomp _

/-- The finite-wedge profile depends continuously on the field in the compact-open topology. -/
theorem continuous_evolveWedgeProfile (h : FiniteWedge) (s t : ℝ) (hst : s < t) :
    Continuous (evolveWedgeProfile h s t hst) := by
  apply ContinuousMap.continuous_of_continuous_uncurry _
  change Continuous (fun p : Field × ℝ => evolveWedge p.1 h s t hst p.2)
  unfold evolveWedge
  refine Continuous.finset_sup'_apply _ fun x _ => continuous_const.add ?_
  exact ((continuous_fieldRow s t hst x).comp continuous_fst).eval continuous_snd

end KPZDirectedLandscape

end
