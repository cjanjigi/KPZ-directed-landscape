-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import GaussianAnalysis.Mollifier.RealBase

@[expose] public section

noncomputable section

open Set MeasureTheory
open scoped Convolution Topology ENNReal ContDiff

namespace GaussianAnalysis.RealMollifier

theorem tests_memLp (φ : RealMollifier) (ε : {a : ℝ // 0 < a}) (y : ℝ) :
    MemLp (fun v => φ.rescale ε (y - v)) 2 volume ∧
    MemLp (φ.intervalFunction ε y) 2 volume :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact GaussianAnalysis.RealMollifier.tests_memLp_provider φ ε y
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end GaussianAnalysis.RealMollifier

end
-- FROZEN_ANCHOR_SUFFIX_END
