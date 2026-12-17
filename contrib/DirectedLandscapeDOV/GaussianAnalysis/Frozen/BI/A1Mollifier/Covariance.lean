module

public import GaussianAnalysis.Frozen.BI.A1Mollifier.Rescale
public import Mathlib.Analysis.Convolution

@[expose] public section

noncomputable section

open scoped Convolution

namespace GaussianAnalysis.RealMollifier

def covariance (φ : RealMollifier) (ε : {a : ℝ // 0 < a}) : ℝ → ℝ :=
  φ.rescale ε ⋆ φ.rescale ε

end GaussianAnalysis.RealMollifier

end
