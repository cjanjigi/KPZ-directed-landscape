module

public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.Instances.Real.Lemmas

@[expose] public section

open Set
open scoped Topology

namespace PathLaws.WholeLine

def unbundleProfiles {ι : Type*} (f : C(ℝ, ι → ℝ)) : ι → C(ℝ, ℝ) :=
  (ContinuousMap.piEquiv ℝ (fun _ : ι => ℝ)).symm f

end PathLaws.WholeLine

end
