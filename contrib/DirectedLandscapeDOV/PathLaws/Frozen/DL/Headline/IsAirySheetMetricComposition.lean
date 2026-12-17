module

public import Mathlib.Topology.ContinuousMap.Basic
public import Mathlib.Topology.Instances.Real.Lemmas

@[expose] public section

namespace PathLaws.DL.Draft

def IsAirySheetMetricComposition (S T Q : C(ℝ × ℝ, ℝ)) : Prop :=
  ∀ x z : ℝ, IsGreatest (Set.range fun y : ℝ => S (x, y) + T (y, z)) (Q (x, z))

end PathLaws.DL.Draft

end
