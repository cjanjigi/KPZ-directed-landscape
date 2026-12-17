-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import PathLaws.Frozen.DL.FiniteLastPassage.GapSum
public import Mathlib.Topology.Order.Compact
import PathLaws.Provider.DL.FiniteLastPassage.GapSumRangeCompactBounded

@[expose] public section

namespace PathLaws.DL

theorem gapSum_range_compact_bounded {k : ℕ} (f : RowProfiles k)
    (xy : TimeInterval) :
    (Set.range (gapSum f (xy := xy))).Nonempty ∧
      IsCompact (Set.range (gapSum f (xy := xy))) ∧
      BddAbove (Set.range (gapSum f (xy := xy))) ∧
      BddBelow (Set.range (gapSum f (xy := xy))) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.DL.gapSum_range_compact_bounded_provider f xy
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws.DL

end
-- FROZEN_ANCHOR_SUFFIX_END
