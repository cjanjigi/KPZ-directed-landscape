module

public import GaussianAnalysis.Frozen.BI.A1Mollifier.RealMollifier

@[expose] public section

noncomputable section



namespace GaussianAnalysis.RealMollifier

def rescale (φ : RealMollifier) (ε : {a : ℝ // 0 < a}) (x : ℝ) : ℝ :=
  (ε : ℝ)⁻¹ * φ.toFun (x / (ε : ℝ))

end GaussianAnalysis.RealMollifier

end
