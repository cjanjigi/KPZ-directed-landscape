module
public import Mathlib
public import PathLaws.LastPassage.ContinuumDyadicCompactEdgeRandomConstant

@[expose] public section

namespace PathLaws.DL

/-- The clipped-edge slab reads the vertex time and its duration endpoint
in the duration chart (DOV `P:mod-land`). -/
theorem compactEdgeSlab_endpoints
    (B : CompactModulusDyadicBox) (K : ℤ)
    (hK : ∀ j, compactEdgeBaseExponent B j ≤ (compactEdgePower j : ℤ) * K)
    (i : Fin 4) (n : ℕ) (e : compactEdgeFamily B K i n) (upper : Bool) :
    let p := if upper then compactEdgeUpperVertex B K i n e
      else compactEdgeLowerVertex B K i n e
    let I := compactEdgeSlab B K hK i n e upper
    I.1.1.1 = p 2 ∧ I.1.2.1 = p 2 + p 3 := by
  -- Unfolding the slab exposes the two entries of its duration chart.
  simp [compactEdgeSlab]

end PathLaws.DL
