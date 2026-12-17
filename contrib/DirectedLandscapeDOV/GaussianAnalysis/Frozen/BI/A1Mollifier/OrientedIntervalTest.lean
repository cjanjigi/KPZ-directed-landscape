module

public import GaussianAnalysis.Frozen.BI.A1Mollifier.OrientedIntervalMemLp

@[expose] public section

noncomputable section

open MeasureTheory

namespace GaussianAnalysis

def orientedIntervalTest (y : ℝ) : Lp ℝ 2 (volume : Measure ℝ) :=
  (orientedInterval_memLp y).toLp (orientedInterval y)

end GaussianAnalysis

end
