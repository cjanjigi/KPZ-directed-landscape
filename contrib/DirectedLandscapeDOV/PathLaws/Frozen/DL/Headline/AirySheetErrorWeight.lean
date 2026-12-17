module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.Instances.Real.Lemmas

@[expose] public section

namespace PathLaws.DL.Draft

noncomputable def airySheetErrorWeight (K : Set (ℝ × ℝ)) (hK : IsCompact K)
    (a : ℝ) (_ha : 1 < a) (o : C(ℝ × ℝ, ℝ)) : ℝ :=
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  a ^ (‖o.restrict K‖ ^ ((3 : ℝ) / 2))

end PathLaws.DL.Draft

end
