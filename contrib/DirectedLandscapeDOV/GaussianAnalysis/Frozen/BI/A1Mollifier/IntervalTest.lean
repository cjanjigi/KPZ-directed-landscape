module

public import GaussianAnalysis.Frozen.BI.A1Mollifier.TestsMemLp

@[expose] public section

noncomputable section

open MeasureTheory

namespace GaussianAnalysis.RealMollifier

def intervalTest (φ : RealMollifier) (ε : {a : ℝ // 0 < a}) (y : ℝ) : Lp ℝ 2 (volume : Measure ℝ) :=
  (φ.tests_memLp ε y).2.toLp (φ.intervalFunction ε y)

end GaussianAnalysis.RealMollifier

end
