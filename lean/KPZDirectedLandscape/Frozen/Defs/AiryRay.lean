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

/-- A parameterization of the upward Airy rays in MQR (3.10)
(landscape.tex lines 695–701). -/
noncomputable def airyRay (u : ℝ) : ℂ :=
  ((|u| / 2 : ℝ) : ℂ) + Complex.I * ((Real.sqrt 3 / 2 * u : ℝ) : ℂ)

end KPZDirectedLandscape

end
