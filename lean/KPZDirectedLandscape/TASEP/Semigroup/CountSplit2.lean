module

public import Mathlib.Probability.Distributions.Poisson.Basic
import KPZDirectedLandscape.TASEP.Semigroup.CountSplit

/-!
# Poisson reindexing at the TASEP attempt rate

The two independent counts have parameters proportional to their elapsed
times. Convolution adds those parameters.
-/

public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators Classical ENNReal NNReal Topology

namespace KPZDirectedLandscape.TASEP

theorem semigroup_poisson_add (N : ℕ) (s t : ℝ≥0) (f : ℕ → ℝ≥0∞) :
    (∑' k : ℕ, ∑' l : ℕ, (poissonMeasure ((N : ℝ≥0) * s) {k} *
        poissonMeasure ((N : ℝ≥0) * t) {l}) * f (k + l)) =
      ∑' n : ℕ, poissonMeasure ((N : ℝ≥0) * (s + t)) {n} * f n := by
  rw [semigroup_count_convolution, poissonMeasure_conv_poissonMeasure, mul_add]

end KPZDirectedLandscape.TASEP
