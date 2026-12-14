module

public import KPZDirectedLandscape.TASEP.Virtual.Recurrence3
public import KPZDirectedLandscape.TASEP.Virtual.ThreeLevels
import Mathlib.Probability.ConditionalProbability
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! The three-level gate applies the explicit rebase to all blocks and to the moment matrix. -/

public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators Classical ENNReal NNReal Topology

namespace KPZDirectedLandscape.TASEP

private theorem virtual_three_step (i m n : Fin 3) (h : m.val + 1 = n.val) (z : ℤ) :
    virtualPolynomial i n (z - 1) - virtualPolynomial i n z = virtualPolynomial i m z := by
  change (Matrix.of (fun i n : Fin 3 => virtualPolynomial i n (z - 1))) i n -
    (Matrix.of (fun i n : Fin 3 => virtualPolynomial i n z)) i n =
    (Matrix.of (fun i n : Fin 3 => virtualPolynomial i n z)) i m
  rw [virtual_three_levels_values, virtual_three_levels_values]
  have hn : n.val < 3 := n.isLt
  by_cases hm : m = 0
  · have hn' : n = 1 := Fin.ext (by rw [hm] at h; exact h.symm)
    subst m
    subst n
    fin_cases i <;> simp [Int.cast_sub]
  · have hm' : m = 1 := by
      have hpos : m.val ≠ 0 := fun he => hm (Fin.ext he)
      exact Fin.ext (by change m.val = 1; omega)
    have hn' : n = 2 := Fin.ext (by rw [hm'] at h; exact h.symm)
    subst m
    subst n
    fin_cases i
    · simp [Int.cast_sub]
      ring
    · simp [Int.cast_sub]
    · simp

/-- The same explicit three-row matrix produces the anchored values on every level
and transports the moments for any terminal column data. -/
theorem virtual_three_levels_gate (L U : ℤ) (g : ℤ → Fin 3 → ℝ) :
    let D : Matrix (RectanglePoint 3 L U) (RectanglePoint 3 L U) ℝ := 1 - rectangleW
    let A : Matrix (Fin 3) (RectanglePoint 3 L U) ℝ := rectangleB * D⁻¹
    let R : Matrix (Fin 3) (Fin 3) ℝ :=
      !![1, -(U : ℝ), (U : ℝ) * ((U : ℝ) + 1) / 2; 0, 1, -(U : ℝ); 0, 0, 1]
    let Q : Matrix (Fin 3) (RectanglePoint 3 L U) ℝ :=
      Matrix.of fun i p => virtualPolynomial i p.1 p.2.val
    R * A = Q ∧ R * (A * rectangleC g) = Q * rectangleC g := by
  have hzero (i n : Fin 3) (hn : n.val = 0) (x : ℤ) :
      virtualPolynomial i n x = virtualPolynomial i n U := by
    have h : n = 0 := Fin.ext hn
    subst n
    change (Matrix.of (fun i n : Fin 3 => virtualPolynomial i n x)) i 0 =
      (Matrix.of (fun i n : Fin 3 => virtualPolynomial i n U)) i 0
    rw [virtual_three_levels_values, virtual_three_levels_values]
    fin_cases i <;> rfl
  have hrebase :=
    virtual_rebase_eq_boundary_mul (L := L) (U := U) virtualPolynomial hzero virtual_three_step
  dsimp only at hrebase
  rw [virtual_three_levels_values] at hrebase
  exact ⟨hrebase, by rw [← Matrix.mul_assoc, hrebase]⟩

end KPZDirectedLandscape.TASEP
