module

public import Mathlib.Analysis.Normed.Module.Normalize
public import Mathlib.Analysis.InnerProductSpace.Basic

@[expose] public section



namespace GaussianAnalysis

noncomputable def unitDirection {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] (g : {g : H // g ≠ 0}) : H :=
  NormedSpace.normalize g.val

end GaussianAnalysis

end
