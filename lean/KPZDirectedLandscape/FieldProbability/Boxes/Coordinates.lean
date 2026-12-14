module

public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.MetricSpace.Isometry
public import Mathlib.Topology.MetricSpace.Pseudo.Pi
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-! Isometric coordinates for the four-parameter field and whole-line profiles. -/

public section

namespace KPZDirectedLandscape.FieldProbability

/-- Flatten the nested product while preserving the campaign's coordinate order. -/
@[expose] def fourCoordinates (z : ℝ × ℝ × ℝ × ℝ) : Fin 4 → ℝ :=
  ![z.1, z.2.1, z.2.2.1, z.2.2.2]

/-- The product and coordinate sup metrics coincide. -/
theorem isometry_fourCoordinates : Isometry fourCoordinates := by
  refine Isometry.of_dist_eq fun a b => le_antisymm ?_ ?_
  · refine (dist_pi_le_iff dist_nonneg).2 fun i => ?_
    have h : dist a b ≤ dist a b := le_rfl
    simp only [Prod.dist_eq, max_le_iff] at h
    obtain ⟨h₀, h₁, h₂, h₃⟩ := h
    fin_cases i
    · exact h₀
    · exact h₁
    · exact h₂
    · exact h₃
  · have h := (dist_pi_le_iff dist_nonneg).1
      (le_rfl : dist (fourCoordinates a) (fourCoordinates b) ≤
        dist (fourCoordinates a) (fourCoordinates b))
    simp only [Prod.dist_eq, max_le_iff]
    exact ⟨h 0, h 1, h 2, h 3⟩

/-- The line has its usual metric as a single-coordinate space. -/
theorem isometry_realOneCoordinate : Isometry (fun x : ℝ => fun _ : Fin 1 => x) := by
  refine Isometry.of_dist_eq fun a b => le_antisymm
    ((dist_pi_le_iff dist_nonneg).2 fun _ => le_rfl) ?_
  exact (dist_pi_le_iff dist_nonneg).1
    (le_rfl : dist (fun _ : Fin 1 => a) (fun _ : Fin 1 => b) ≤
      dist (fun _ : Fin 1 => a) (fun _ : Fin 1 => b)) 0

end KPZDirectedLandscape.FieldProbability
