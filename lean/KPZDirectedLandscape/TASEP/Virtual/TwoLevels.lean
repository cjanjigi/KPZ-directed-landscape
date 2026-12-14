module

public import KPZDirectedLandscape.TASEP.Virtual.Recurrence3
public import KPZDirectedLandscape.TASEP.Virtual.Recurrence2
public import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Probability.ConditionalProbability
import Mathlib.Tactic.FinCases

/-! The two-level gate for all virtual blocks and the terminal moments. -/

public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators Classical ENNReal NNReal Topology

namespace KPZDirectedLandscape.TASEP

theorem virtual_two_levels_values (z : ℤ) :
    Matrix.of (fun i n : Fin 2 => virtualPolynomial i n z) = !![1, -(z : ℝ); 0, 1] := by
  ext i n
  fin_cases i <;> fin_cases n
  · rfl
  · change anchoredDifferenceInverse 0 (fun _ => 1) z = -(z : ℝ)
    rw [virtual_anchored_one]
  · rfl
  · rfl

/-- Subtracting U times the second row performs the same rebase on both levels and on
every terminal moment column. -/
theorem virtual_two_levels_gate (L U : ℤ) (g : ℤ → Fin 2 → ℝ) :
    let D : Matrix (RectanglePoint 2 L U) (RectanglePoint 2 L U) ℝ := 1 - rectangleW
    let A : Matrix (Fin 2) (RectanglePoint 2 L U) ℝ := rectangleB * D⁻¹
    let R : Matrix (Fin 2) (Fin 2) ℝ := !![1, -(U : ℝ); 0, 1]
    let Q : Matrix (Fin 2) (RectanglePoint 2 L U) ℝ :=
      Matrix.of fun i p => virtualPolynomial i p.1 p.2.val
    R * A = Q ∧ R * (A * rectangleC g) = Q * rectangleC g := by
  have hzero (i n : Fin 2) (hn : n.val = 0) (x : ℤ) :
      virtualPolynomial i n x = virtualPolynomial i n U := by
    have h : n = 0 := Fin.ext hn
    subst n
    change (Matrix.of (fun i n : Fin 2 => virtualPolynomial i n x)) i 0 =
      (Matrix.of (fun i n : Fin 2 => virtualPolynomial i n U)) i 0
    rw [virtual_two_levels_values, virtual_two_levels_values]
    fin_cases i <;> rfl
  have hsucc (i m n : Fin 2) (h : m.val + 1 = n.val) (z : ℤ) :
      virtualPolynomial i n (z - 1) - virtualPolynomial i n z = virtualPolynomial i m z := by
    have hm : m = 0 := Fin.ext (by have := n.isLt; omega)
    have hn : n = 1 := Fin.ext (by rw [hm] at h; exact h.symm)
    subst m
    subst n
    change (Matrix.of (fun i n : Fin 2 => virtualPolynomial i n (z - 1))) i 1 -
      (Matrix.of (fun i n : Fin 2 => virtualPolynomial i n z)) i 1 =
      (Matrix.of (fun i n : Fin 2 => virtualPolynomial i n z)) i 0
    rw [virtual_two_levels_values, virtual_two_levels_values]
    fin_cases i <;> simp [Int.cast_sub]
  have hrebase := virtual_rebase_eq_boundary_mul (L := L) (U := U) virtualPolynomial hzero hsucc
  dsimp only at hrebase
  rw [virtual_two_levels_values] at hrebase
  exact ⟨hrebase, by rw [← Matrix.mul_assoc, hrebase]⟩

end KPZDirectedLandscape.TASEP
