module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import KPZDirectedLandscape.Frozen.Defs.FiniteWedge
public import KPZDirectedLandscape.Frozen.Defs.WedgeTransform
public import KPZDirectedLandscape.Frozen.Defs.ScatterContour
public import KPZDirectedLandscape.Frozen.Defs.ScatterTangent

/-! Landscape campaign frozen definition (D-K2). -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal

namespace KPZDirectedLandscape

/-- The double-contour integrand of the finite-wedge scattering kernel
(landscape.tex lines 674–683). -/
noncomputable def wedgeScatterIntegrand {m : ℕ} (h : FiniteWedge) (r : Set.Ioi (0 : ℝ))
    (ξ : Fin m → ℝ) (u v : Fin m × ℝ) (a b : ℝ) : ℂ :=
  let lam := scatterContour a
  let mu := scatterContour b
  Complex.exp ((r : ℝ) * ((lam : ℂ) ^ 3 + (mu : ℂ) ^ 3) / 3 -
    ξ u.1 * (lam : ℂ) ^ 2 + ξ v.1 * (mu : ℂ) ^ 2 - u.2 * (lam : ℂ) - v.2 * (mu : ℂ)) *
    wedgeTransform h lam mu * scatterTangent a * scatterTangent b /
      (2 * Real.pi * Complex.I) ^ 2

end KPZDirectedLandscape

end
