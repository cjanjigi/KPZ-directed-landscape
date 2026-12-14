module

public import KPZDirectedLandscape.TASEP.Height.Defs
public import KPZDirectedLandscape.TASEP.Law.Defs
public import KPZDirectedLandscape.TASEP.Pack.Particles2

/-!
# Packed height distribution

The distribution uses physical time twice the centering term in the unscaled
height, as in MQR (3.1).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators Classical ENNReal NNReal Topology

namespace KPZDirectedLandscape.TASEP

noncomputable def packedCdf {k m : ℕ} (h : PackedWedge k) (ε t : Positive)
    (ξ a : Fin m → ℝ) : ℝ :=
  (law ⟨2 * t.val / (ε.val * Real.sqrt ε.val), by
    exact div_nonneg (mul_nonneg (by norm_num) t.property.le)
      (mul_nonneg ε.property.le (Real.sqrt_nonneg _))⟩
    (configOfSites (packedSites h ε))).real
    {y | ∀ i, packedHeight h ε t y (ξ i) ≤ a i}

end KPZDirectedLandscape.TASEP
