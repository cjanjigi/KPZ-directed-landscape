module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Distributions.Gaussian.Real
public import KPZDirectedLandscape.Frozen.Defs.FiniteWedge
public import KPZDirectedLandscape.Frozen.Defs.GridGaussian
public import KPZDirectedLandscape.Frozen.Defs.WedgeGrid
public import KPZDirectedLandscape.Frozen.Defs.RightHalfPlane
public import KPZDirectedLandscape.Frozen.Defs.WedgeTransformIntegrand

/-! Landscape campaign frozen definition (D-K2). -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal

namespace KPZDirectedLandscape

/-- The Brownian Lebesgue hitting transform for finite wedges on the two open right
half-planes (landscape.tex lines 632–640 and 695–703). -/
noncomputable def wedgeTransform (h : FiniteWedge) (lam mu : RightHalfPlane) : ℂ :=
  ∫ z : ℝ, ∫ w, wedgeTransformIntegrand h lam mu z w ∂gridGaussian (wedgeGrid h)

end KPZDirectedLandscape

end
