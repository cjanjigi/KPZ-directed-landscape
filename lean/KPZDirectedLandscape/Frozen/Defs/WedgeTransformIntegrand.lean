module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Distributions.Gaussian.Real
public import KPZDirectedLandscape.Frozen.Defs.FiniteWedge
public import KPZDirectedLandscape.Frozen.Defs.GridBrownian
public import KPZDirectedLandscape.Frozen.Defs.WedgeRadius
public import KPZDirectedLandscape.Frozen.Defs.WedgeGrid
public import KPZDirectedLandscape.Frozen.Defs.RightHalfPlane

/-! Landscape campaign frozen definition (D-K2). -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal

namespace KPZDirectedLandscape

/-- The finite-grid integrand of the weighted Brownian hitting transform
(landscape.tex lines 412–415, 632–640 and 695–703). -/
noncomputable def wedgeTransformIntegrand (h : FiniteWedge) (lam mu : RightHalfPlane)
    (z : ℝ) (w : wedgeGrid h → ℝ) : ℂ := by
  classical
  let R := wedgeRadius h
  let J := wedgeGrid h
  let X := fun (x : J) => z + gridBrownian J w x
  exact
    if ∃ i : h.sites, X ⟨i, by simp [J, wedgeGrid, i.property]⟩ ≤ h.height i
    then Complex.exp ((lam : ℂ) * X ⟨-R, by simp [J, R, wedgeGrid]⟩ +
      (mu : ℂ) * X ⟨R, by simp [J, R, wedgeGrid]⟩ - R * ((lam : ℂ) ^ 2 + (mu : ℂ) ^ 2))
    else 0

end KPZDirectedLandscape

end
