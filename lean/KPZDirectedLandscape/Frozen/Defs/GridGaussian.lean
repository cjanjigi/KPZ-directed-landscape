module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Distributions.Gaussian.Real
public import KPZDirectedLandscape.Frozen.Defs.GridIncrementVariance

/-! Landscape campaign frozen definition (D-K2). -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal

namespace KPZDirectedLandscape

/-- The independent Gaussian increments on the finite grid on each side of zero
(landscape.tex lines 214 and 695–703, MQR (3.11)). -/
noncomputable def gridGaussian (J : Finset ℝ) : Measure (J → ℝ) :=
  Measure.pi fun x => gaussianReal 0 (gridIncrementVariance J x)

end KPZDirectedLandscape

end
