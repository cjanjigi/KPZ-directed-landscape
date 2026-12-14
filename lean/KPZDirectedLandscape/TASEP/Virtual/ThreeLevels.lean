module

public import KPZDirectedLandscape.TASEP.Virtual.Recurrence2
public import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Probability.ConditionalProbability
import Mathlib.Tactic.FinCases

/-! The three-level polynomial table, including the blocks before birth. -/

public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators Classical ENNReal NNReal Topology

namespace KPZDirectedLandscape.TASEP

theorem virtual_three_levels_values (z : ℤ) :
    Matrix.of (fun i n : Fin 3 => virtualPolynomial i n z) =
      !![1, -(z : ℝ), (z : ℝ) * ((z : ℝ) + 1) / 2;
         0, 1, -(z : ℝ);
         0, 0, 1] := by
  ext i n
  fin_cases i <;> fin_cases n
  · rfl
  · change anchoredDifferenceInverse 0 (fun _ => 1) z = -(z : ℝ)
    rw [virtual_anchored_one]
  · change anchoredDifferenceInverse 0 (anchoredDifferenceInverse 0 (fun _ => 1)) z =
      (z : ℝ) * ((z : ℝ) + 1) / 2
    rw [virtual_anchored_one, virtual_anchored_neg]
  · rfl
  · rfl
  · change anchoredDifferenceInverse 0 (fun _ => 1) z = -(z : ℝ)
    rw [virtual_anchored_one]
  · rfl
  · rfl
  · rfl

end KPZDirectedLandscape.TASEP
