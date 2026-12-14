module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Distributions.Gaussian.Real
public import KPZDirectedLandscape.Frozen.Defs.FiniteWedge
public import KPZDirectedLandscape.Frozen.Defs.GridGaussian
public import KPZDirectedLandscape.Frozen.Defs.HittingAiryIntegrand

/-! Landscape campaign frozen definition (D-K2). -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal

namespace KPZDirectedLandscape

/-- MQR's Brownian first-hit Airy kernel (3.11) for a finite set of heights on the chosen
half-line (landscape.tex lines 695–703). -/
noncomputable def hittingAiryKernel (h : FiniteWedge) (left : Bool)
    (r : Set.Ioi (0 : ℝ)) (x z v : ℝ) : ℝ :=
  ∑ i : h.sites, ∫ w, hittingAiryIntegrand h left r x z v i w ∂gridGaussian h.sites

end KPZDirectedLandscape

end
