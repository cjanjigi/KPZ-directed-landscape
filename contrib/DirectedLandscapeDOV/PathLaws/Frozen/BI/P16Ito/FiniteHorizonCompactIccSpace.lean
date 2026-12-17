module

public import Mathlib.Topology.Instances.NNReal.Lemmas
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.Maps.Proper.Basic

@[expose] public section

namespace PathLaws

open Set
open scoped NNReal

instance finiteHorizonCompactIccSpace (T : ℝ≥0) : CompactIccSpace (Set.Iic T) where
  isCompact_Icc := by
    intro s t
    exact isClosed_Iic.isClosedEmbedding_subtypeVal.isProperMap.isCompact_preimage
      (isCompact_Icc (a := s.1) (b := t.1))

end PathLaws

end
