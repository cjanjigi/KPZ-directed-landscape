module

public import KPZDirectedLandscape.Frozen.Defs.FiniteWedge
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-! Indexed coordinates of a finite wedge with distinct sites. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace KPZDirectedLandscape.KPZFixedPoint

noncomputable def indexedWedge {n : ℕ} (x a : Fin (n + 1) → ℝ) : FiniteWedge := by
  classical
  exact ⟨Finset.univ.image x, Finset.univ_nonempty.image x,
    fun y => ∑ i, if x i = y.val then a i else 0⟩

/-- Identify the ordered labels with the subtype of sites. -/
noncomputable def indexedWedgeEquiv {n : ℕ} {x a : Fin (n + 1) → ℝ}
    (hx : Function.Injective x) : Fin (n + 1) ≃ (indexedWedge x a).sites :=
  Equiv.ofBijective (fun i => ⟨x i, Finset.mem_image_of_mem x (Finset.mem_univ i)⟩)
    ⟨fun _ _ h => hx (congrArg Subtype.val h), by
      rintro ⟨y, hy⟩
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy
      exact ⟨i, rfl⟩⟩

@[simp] theorem indexedWedgeEquiv_val {n : ℕ} {x a : Fin (n + 1) → ℝ}
    (hx : Function.Injective x) (i : Fin (n + 1)) :
    ((indexedWedgeEquiv (a := a) hx i : (indexedWedge x a).sites) : ℝ) = x i := rfl

theorem indexedWedge_height_equiv {n : ℕ} {x a : Fin (n + 1) → ℝ}
    (hx : Function.Injective x) (i : Fin (n + 1)) :
    (indexedWedge x a).height (indexedWedgeEquiv hx i) = a i := by
  classical
  change (∑ j, if x j = x i then a j else 0) = a i
  simp only [hx.eq_iff, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

theorem indexedWedge_card_eq {n : ℕ} {x a : Fin (n + 1) → ℝ} (hx : Function.Injective x) :
    (indexedWedge x a).sites.card = n + 1 := by
  simpa only [Fintype.card_coe, Fintype.card_fin] using
    (Fintype.card_congr (indexedWedgeEquiv (a := a) hx)).symm

end KPZDirectedLandscape.KPZFixedPoint
