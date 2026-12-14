module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Distributions.Gaussian.Real

/-! Landscape campaign frozen definition (D-K2). -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal

namespace KPZDirectedLandscape

/-- Distance along the chosen half-line, using the split at zero
(landscape.tex line 703, MQR (4.5)). -/
def sideDistance (left : Bool) (x : ℝ) : ℝ := if left then -x else x

end KPZDirectedLandscape

end
