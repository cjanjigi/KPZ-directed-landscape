module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Distributions.Gaussian.Real
public import KPZDirectedLandscape.Frozen.Defs.AiryIntegrand

/-! Landscape campaign frozen definition (D-K2). -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal

namespace KPZDirectedLandscape

/-- The real free Airy kernel, MQR (3.10) (landscape.tex lines 695–701). -/
noncomputable def airyKernel (r : Set.Ioi (0 : ℝ)) (x z v : ℝ) : ℝ :=
  (∫ u : ℝ, airyIntegrand r x z v u).re

end KPZDirectedLandscape

end
