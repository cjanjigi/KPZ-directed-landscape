module

public import KPZDirectedLandscape.TASEP.Config.Coordinates
public import KPZDirectedLandscape.TASEP.Boundary.Degree
public import Mathlib.Data.Finset.Sort
public import Mathlib.Order.Interval.Finset.Fin
import KPZDirectedLandscape.TASEP.Boundary.Centers2
import KPZDirectedLandscape.TASEP.Boundary.Solve

/-! MQR (2.14), including the explicit initial row used in (2.15) and (2.17). -/

public section

namespace KPZDirectedLandscape.TASEP

/-- At one row, equality at the particle position propagates in both directions. -/
private theorem boundary_particle_row_ext {a : ℤ} {g h : ℤ → ℝ} (ha : g a = h a)
    (hdiff : ∀ z, 2 * g (z - 1) - g z = 2 * h (z - 1) - h z) : g = h := by
  have hoffset (i : ℤ) : g (a + i) = h (a + i) := by
    induction i using Int.induction_on with
    | zero => simpa only [add_zero] using ha
    | succ i ih =>
      have hprev : a + ((i : ℤ) + 1) - 1 = a + i := by omega
      have heq := hdiff (a + ((i : ℤ) + 1))
      rw [hprev, ih] at heq
      exact sub_right_inj.mp heq
    | pred i ih =>
      have hprev : a + -(i : ℤ) - 1 = a + (-(i : ℤ) - 1) := by omega
      have heq := hdiff (a + -(i : ℤ))
      rw [hprev, ih] at heq
      exact mul_left_cancel₀ two_ne_zero (sub_left_inj.mp heq)
  funext z
  have hz : a + (z - a) = z := by omega
  simpa only [hz] using hoffset (z - a)

/-- The terminal value, particle zeros, and backward recursion determine a unique family. -/
theorem phi_boundary_problem {N : ℕ} (y : Config N) (n j : Fin N) (_hjn : j ≤ n) :
    ∃! h : Fin (n.val - j.val + 1) → ℤ → ℝ,
      (∀ z, h (Fin.last _) z = (2 : ℝ) ^ (z - y.val j)) ∧
      (∀ l : Fin (n.val - j.val), h l.castSucc (y.val ⟨n.val - l.val, by omega⟩) = 0) ∧
      (∀ (l : Fin (n.val - j.val)) z,
        2 * h l.castSucc (z - 1) - h l.castSucc z = h l.succ z) := by
  obtain ⟨h, ⟨hlast, hzero, hrec, _⟩, _⟩ :=
    boundary_problem_ofFn (fun l : Fin (n.val - j.val) => y.val ⟨n.val - l.val, by omega⟩)
      (y.val j)
  refine ⟨h, ⟨hlast, hzero, hrec⟩, ?_⟩
  rintro g ⟨hglast, hgzero, hgrec⟩
  funext l
  induction l using Fin.reverseInduction with
  | last => exact funext fun z => (hglast z).trans (hlast z).symm
  | cast l ih =>
    apply boundary_particle_row_ext ((hgzero l).trans (hzero l).symm)
    intro z
    rw [hgrec l, hrec l, ih]

/-- Every solution of the boundary problem has the explicit polynomial initial row. -/
theorem phi_boundary_problem_eval_zero {N : ℕ} (y : Config N) (n j : Fin N) (hjn : j ≤ n)
    (h : Fin (n.val - j.val + 1) → ℤ → ℝ)
    (hlast : ∀ z, h (Fin.last _) z = (2 : ℝ) ^ (z - y.val j))
    (hzero : ∀ l : Fin (n.val - j.val), h l.castSucc (y.val ⟨n.val - l.val, by omega⟩) = 0)
    (hrec : ∀ (l : Fin (n.val - j.val)) z,
      2 * h l.castSucc (z - 1) - h l.castSucc z = h l.succ z) :
    ∀ z, h 0 z = (2 : ℝ) ^ z * boundaryPolynomial
      ((Finset.Ioc j n).sort (· ≥ ·) |>.map y.val) (y.val j) z := by
  rw [boundary_particle_centers_eq_ofFn]
  obtain ⟨g, ⟨hglast, hgzero, hgrec, hgeval⟩, _⟩ :=
    boundary_problem_ofFn (fun l : Fin (n.val - j.val) => y.val ⟨n.val - l.val, by omega⟩)
      (y.val j)
  have heq : h = g :=
    (phi_boundary_problem y n j hjn).unique ⟨hlast, hzero, hrec⟩ ⟨hglast, hgzero, hgrec⟩
  rw [heq]
  exact hgeval

end KPZDirectedLandscape.TASEP
