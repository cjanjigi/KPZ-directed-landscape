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

/-- Its tangent for parameterized contour integration (landscape.tex lines 626–630). -/
noncomputable def scatterTangent (u : ℝ) : ℂ :=
  ((u / Real.sqrt (1 + u ^ 2) : ℝ) : ℂ) + Complex.I

end KPZDirectedLandscape

end
