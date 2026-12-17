module

public import Mathlib.Analysis.Calculus.Deriv.Basic

@[expose] public section

open Filter
open scoped Topology

namespace GaussianAnalysis

noncomputable def scalarSectionDerivative {R : Type*} (q : ℝ × R → ℝ) (z : ℝ × R) : ℝ := by
  classical
  exact
    if hc : ∃ l : ℝ,
        Tendsto
          (fun n : ℕ =>
            (q (z.1 + ((n : ℝ) + 1)⁻¹, z.2) - q z) / ((n : ℝ) + 1)⁻¹)
          atTop (𝓝 l)
    then Classical.choose hc
    else 0

end GaussianAnalysis

end
