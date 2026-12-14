module

public import KPZDirectedLandscape.Brownian.Fdd.Increment
public import Mathlib.Analysis.Real.Sqrt

/-! Signed-time normalization of a continuous Brownian path along a ray. -/

public section

open scoped NNReal

namespace KPZDirectedLandscape.Brownian

/-- Remove signed-time drift and normalize to unit diffusion along the selected ray. -/
@[expose] noncomputable def standardizedHalf (d : ℝ≥0) (m : ℝ)
    (time : ℝ≥0 → ℝ) (t : ℝ≥0) (f : C(ℝ, ℝ)) : ℝ :=
  (Real.sqrt (d : ℝ))⁻¹ * (f (time t) - m * time t)

end KPZDirectedLandscape.Brownian
