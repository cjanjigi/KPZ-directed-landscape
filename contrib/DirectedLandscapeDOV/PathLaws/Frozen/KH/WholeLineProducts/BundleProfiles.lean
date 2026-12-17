module

public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.Instances.Real.Lemmas

@[expose] public section

open Set
open scoped Topology

namespace PathLaws.WholeLine

def bundleProfiles {ι : Type*} (f : ι → C(ℝ, ℝ)) : C(ℝ, ι → ℝ) :=
  ContinuousMap.piEquiv ℝ (fun _ : ι => ℝ) f

end PathLaws.WholeLine

end
