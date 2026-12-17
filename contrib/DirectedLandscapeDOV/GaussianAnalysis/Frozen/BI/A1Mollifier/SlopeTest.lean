module

public import GaussianAnalysis.Frozen.BI.A1Mollifier.TestsMemLp

@[expose] public section

noncomputable section

open MeasureTheory

namespace GaussianAnalysis.RealMollifier

def slopeTest (φ : RealMollifier) (ε : {a : ℝ // 0 < a}) (y : ℝ) : Lp ℝ 2 (volume : Measure ℝ) :=
  (φ.tests_memLp ε y).1.toLp (fun v => φ.rescale ε (y - v))

end GaussianAnalysis.RealMollifier

end
