-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import PathLaws.Frozen.DL.FiniteLastPassage.LastPassage
public import PathLaws.Frozen.DL.FiniteLastPassage.GapSum
import PathLaws.Provider.DL.FiniteLastPassage.LastPassageEqEndpointsSubSInfGapSum

@[expose] public section

namespace PathLaws.DL

theorem lastPassage_eq_endpoints_sub_sInf_gapSum {k : ℕ} (f : RowProfiles k)
    (xy : TimeInterval) :
    lastPassage f xy = f (Fin.last k) xy.val.2 - f 0 xy.val.1 -
      sInf (Set.range (gapSum f (xy := xy))) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.DL.lastPassage_eq_endpoints_sub_sInf_gapSum_provider f xy
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws.DL

end
-- FROZEN_ANCHOR_SUFFIX_END
