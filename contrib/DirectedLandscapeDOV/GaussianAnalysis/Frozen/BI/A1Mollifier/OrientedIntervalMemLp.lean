-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import GaussianAnalysis.Mollifier.OrientedInterval

@[expose] public section

noncomputable section

open MeasureTheory

namespace GaussianAnalysis

theorem orientedInterval_memLp (y : ℝ) :
    MemLp (orientedInterval y) 2 volume :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact GaussianAnalysis.orientedInterval_memLp_provider y
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end GaussianAnalysis

end
-- FROZEN_ANCHOR_SUFFIX_END
