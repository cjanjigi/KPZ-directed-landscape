-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import PathLaws.Frozen.DL.Headline.IsDirectedLandscapeLaw
import PathLaws.Provider.DL.Headline.DirectedLandscapeExistsUnique

@[expose] public section

open MeasureTheory

namespace PathLaws.DL.Draft

theorem directedLandscape_exists_unique :
    ∃! P : ProbabilityMeasure C(DirectedLandscapeDomain, ℝ), IsDirectedLandscapeLaw P :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.DL.directedLandscape_exists_unique_provider
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws.DL.Draft

end
-- FROZEN_ANCHOR_SUFFIX_END
