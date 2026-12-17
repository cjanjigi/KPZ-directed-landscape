-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import PathLaws.Frozen.DL.FiniteLastPassage.LastPassage
public import PathLaws.Frozen.DL.FiniteComposition.LeftOfSeam
public import PathLaws.Frozen.DL.FiniteComposition.RightOfSeam
public import PathLaws.Frozen.DL.FiniteComposition.PrefixRows
public import PathLaws.Frozen.DL.FiniteComposition.CommonRowSuffix
import PathLaws.Provider.DL.FiniteComposition.LastPassageCompCommonRow

@[expose] public section

namespace PathLaws.DL

theorem lastPassage_comp_common_row (a b : ℕ) (f : RowProfiles (a + b))
    (xy : TimeInterval) :
    lastPassage f xy =
      sSup (Set.range (fun z : Set.Icc xy.val.1 xy.val.2 =>
        lastPassage (prefixRows (a := a) (b := b) f) (TimeInterval.leftOfSeam xy z) +
          lastPassage (commonRowSuffix (a := a) (b := b) f)
            (TimeInterval.rightOfSeam xy z))) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.DL.lastPassage_comp_common_row_provider a b f xy
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws.DL

end
-- FROZEN_ANCHOR_SUFFIX_END
