module

public import KPZDirectedLandscape.TASEP.Boundary.Degree
import KPZDirectedLandscape.TASEP.Poly.Uniqueness
import Mathlib.Algebra.GroupWithZero.Units.Basic
import Mathlib.Data.List.OfFn
import Mathlib.Tactic.Ring

/-! Solve the backward heat equation from the suffix of centers remaining at each row. -/

public section

namespace KPZDirectedLandscape.TASEP

private theorem boundary_zpow_step (z : ℤ) :
    2 * (2 : ℝ) ^ (z - 1) = (2 : ℝ) ^ z := by
  rw [zpow_sub₀ two_ne_zero, zpow_one, mul_comm, div_mul_cancel₀ _ two_ne_zero]

/-- At one row, conjugation reduces uniqueness to uniqueness of an anchored difference. -/
private theorem boundary_row_ext {a : ℤ} {g h : ℤ → ℝ} (ha : g a = h a)
    (hdiff : ∀ z, 2 * g (z - 1) - g z = 2 * h (z - 1) - h z) : g = h := by
  let normalize (f : ℤ → ℝ) (z : ℤ) := f z / (2 : ℝ) ^ z
  have hshift (f : ℤ → ℝ) (z : ℤ) :
      normalize f (z - 1) = 2 * f (z - 1) / (2 : ℝ) ^ z := by
    change f (z - 1) / (2 : ℝ) ^ (z - 1) = _
    apply (div_eq_div_iff (zpow_ne_zero _ two_ne_zero) (zpow_ne_zero _ two_ne_zero)).2
    rw [← boundary_zpow_step z]
    ring
  have heq : normalize g = normalize h := by
    apply anchoredDifference_ext
    · change g a / (2 : ℝ) ^ a = h a / (2 : ℝ) ^ a
      rw [ha]
    · intro z
      rw [hshift, hshift]
      change 2 * g (z - 1) / (2 : ℝ) ^ z - g z / (2 : ℝ) ^ z =
        2 * h (z - 1) / (2 : ℝ) ^ z - h z / (2 : ℝ) ^ z
      simp only [div_sub_div_same, hdiff z]
  funext z
  exact (div_left_inj' (zpow_ne_zero z two_ne_zero)).mp (congrFun heq z)

/-- The backward boundary problem for an arbitrary ordered sequence of centers. -/
theorem boundary_problem_ofFn {k : ℕ} (a : Fin k → ℤ) (c : ℤ) :
    ∃! h : Fin (k + 1) → ℤ → ℝ,
      (∀ z, h (Fin.last _) z = (2 : ℝ) ^ (z - c)) ∧
      (∀ l : Fin k, h l.castSucc (a l) = 0) ∧
      (∀ (l : Fin k) z, 2 * h l.castSucc (z - 1) - h l.castSucc z = h l.succ z) ∧
      (∀ z, h 0 z = (2 : ℝ) ^ z * boundaryPolynomial (List.ofFn a) c z) := by
  let centers := List.ofFn a
  let h (l : Fin (k + 1)) (z : ℤ) := (2 : ℝ) ^ z * boundaryPolynomial (centers.drop l.val) c z
  have hdrop (l : Fin k) : centers.drop l.val = a l :: centers.drop (l.val + 1) := by
    have hl : l.val < centers.length := by simp [centers]
    rw [List.drop_eq_getElem_cons hl]
    simp only [centers, List.getElem_ofFn]
  have hlast (z : ℤ) : h (Fin.last k) z = (2 : ℝ) ^ (z - c) := by
    have hlen : centers.length = k := List.length_ofFn
    change (2 : ℝ) ^ z * boundaryPolynomial (centers.drop k) c z = _
    rw [← hlen, List.drop_length]
    change (2 : ℝ) ^ z * (2 : ℝ) ^ (-c) = _
    rw [← zpow_add₀ two_ne_zero, Int.sub_eq_add_neg]
  have hanchor (l : Fin k) : h l.castSucc (a l) = 0 := by
    change (2 : ℝ) ^ (a l) * boundaryPolynomial (centers.drop l.val) c (a l) = 0
    rw [hdrop l, boundaryPolynomial_cons_anchor, mul_zero]
  have hstep (l : Fin k) (z : ℤ) :
      2 * h l.castSucc (z - 1) - h l.castSucc z = h l.succ z := by
    change 2 * ((2 : ℝ) ^ (z - 1) * boundaryPolynomial (centers.drop l.val) c (z - 1)) -
      (2 : ℝ) ^ z * boundaryPolynomial (centers.drop l.val) c z =
        (2 : ℝ) ^ z * boundaryPolynomial (centers.drop (l.val + 1)) c z
    rw [hdrop l, ← mul_assoc, boundary_zpow_step, ← mul_sub, boundaryPolynomial_cons_sub]
  refine ⟨h, ⟨hlast, hanchor, hstep, fun _ => rfl⟩, ?_⟩
  rintro g ⟨hglast, hganchor, hgstep, _⟩
  funext l
  induction l using Fin.reverseInduction with
  | last => exact funext fun z => (hglast z).trans (hlast z).symm
  | cast l ih =>
      apply boundary_row_ext ((hganchor l).trans (hanchor l).symm)
      intro z
      rw [hgstep l, hstep l, ih]

end KPZDirectedLandscape.TASEP
