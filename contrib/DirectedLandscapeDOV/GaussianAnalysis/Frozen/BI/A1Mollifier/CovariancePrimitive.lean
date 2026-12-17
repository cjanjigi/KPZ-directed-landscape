module

public import GaussianAnalysis.Frozen.BI.A1Mollifier.Covariance
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

@[expose] public section

noncomputable section

open MeasureTheory

namespace GaussianAnalysis.RealMollifier

def covariancePrimitive (φ : RealMollifier) (ε : {a : ℝ // 0 < a}) (d : ℝ) : ℝ :=
  ∫ z in 0..d, φ.covariance ε z

end GaussianAnalysis.RealMollifier

end
