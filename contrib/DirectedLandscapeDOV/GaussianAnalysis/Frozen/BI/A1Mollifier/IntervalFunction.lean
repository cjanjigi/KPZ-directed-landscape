module

public import GaussianAnalysis.Frozen.BI.A1Mollifier.Rescale
public import GaussianAnalysis.Frozen.BI.A1Mollifier.OrientedInterval
public import Mathlib.Analysis.Convolution

@[expose] public section

noncomputable section

open scoped Convolution

namespace GaussianAnalysis.RealMollifier

def intervalFunction (φ : RealMollifier) (ε : {a : ℝ // 0 < a}) (y : ℝ) : ℝ → ℝ :=
  φ.rescale ε ⋆ orientedInterval y

end GaussianAnalysis.RealMollifier

end
