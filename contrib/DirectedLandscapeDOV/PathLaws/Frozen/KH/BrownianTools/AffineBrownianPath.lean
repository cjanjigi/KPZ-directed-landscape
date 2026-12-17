module

public import PathLaws.Frozen.KH.BrownianTools.LinearDriftPath

@[expose] public section

open Set
universe u v

namespace PathLaws

noncomputable def affineBrownianPath (σ m : ℝ) (w : C(ℝ, ℝ)) : C(ℝ, ℝ) :=
  σ • w + linearDriftPath m

end PathLaws

end
