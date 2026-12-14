module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Distributions.Gaussian.Real
public import KPZDirectedLandscape.Frozen.Defs.FiniteWedge

/-! Landscape campaign frozen definition (D-K2). -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal

namespace KPZDirectedLandscape

/-- A symmetric grid radius containing the wedge support (landscape.tex lines 695–703). -/
noncomputable def wedgeRadius (h : FiniteWedge) : ℝ := by
  classical
  exact (insert (0 : ℝ) (h.sites.image abs)).max' (Finset.insert_nonempty _ _)

end KPZDirectedLandscape

end
