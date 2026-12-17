-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import PathLaws.Frozen.KH.SemiDiscreteKernel.Simplex
public import Mathlib.Topology.Order.Monotone
import PathLaws.KH.Provider.SemiDiscreteKernel.IsCompactSimplex

@[expose] public section

open Set

namespace PathLaws.Polymer.SemiDiscrete

theorem isCompact_simplex (d : ℕ) (x y : ℝ) : IsCompact (simplex d x y) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.Polymer.SemiDiscrete.isCompact_simplex_provider d x y
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws.Polymer.SemiDiscrete

end
-- FROZEN_ANCHOR_SUFFIX_END
