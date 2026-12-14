module

import KPZDirectedLandscape.Brownian.Window.Coordinates
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Topology.Bases
import Mathlib.Topology.Order.Compact

/-! The minimum against a translated barrier is attained and is measurable on
the relative-window carrier. The carrier contains time zero even for a
window of length zero. -/

namespace KPZDirectedLandscape.Brownian

open MeasureTheory Set TopologicalSpace
open scoped NNReal

private def contactGap (a : ℝ) (T : ℝ≥0) (g : C(ℝ, ℝ))
    (w : C(Icc (0 : ℝ) (T : ℝ), ℝ)) (u : Icc (0 : ℝ) (T : ℝ)) : ℝ :=
  w u - g (a + u.val)

private noncomputable def contactMinimum (a : ℝ) (T : ℝ≥0) (g : C(ℝ, ℝ))
    (w : C(Icc (0 : ℝ) (T : ℝ), ℝ)) : ℝ :=
  sInf (range (contactGap a T g w))

private theorem continuous_contactGap (a : ℝ) (T : ℝ≥0) (g : C(ℝ, ℝ))
    (w : C(Icc (0 : ℝ) (T : ℝ), ℝ)) : Continuous (contactGap a T g w) :=
  w.continuous.sub (g.continuous.comp (continuous_const.add continuous_subtype_val))

private theorem isLeast_contactMinimum (a : ℝ) (T : ℝ≥0) (g : C(ℝ, ℝ))
    (w : C(Icc (0 : ℝ) (T : ℝ), ℝ)) :
    IsLeast (range (contactGap a T g w)) (contactMinimum a T g w) :=
  (isCompact_range (continuous_contactGap a T g w)).isLeast_sInf
    ⟨_, ⟨⟨0, le_rfl, T.coe_nonneg⟩, rfl⟩⟩

private theorem measurable_contactMinimum (a : ℝ) (T : ℝ≥0) (g : C(ℝ, ℝ)) :
    Measurable (contactMinimum a T g) := by
  let I := Icc (0 : ℝ) (T : ℝ)
  let : Nonempty I := ⟨⟨0, le_rfl, T.coe_nonneg⟩⟩
  obtain ⟨D, hDcount, hDdense⟩ := exists_countable_dense I
  let : Countable D := hDcount.to_subtype
  let : Nonempty D := hDdense.nonempty.to_subtype
  have hInf (w : C(I, ℝ)) : contactMinimum a T g w = ⨅ u : D, contactGap a T g w u.val := by
    have hLeast := isLeast_contactMinimum a T g w
    have hLower (u : D) : contactMinimum a T g w ≤ contactGap a T g w u.val :=
      hLeast.2 (mem_range_self u.val)
    have hBdd : BddBelow (range fun u : D => contactGap a T g w u.val) := by
      refine ⟨contactMinimum a T g w, ?_⟩
      rintro _ ⟨u, rfl⟩
      exact hLower u
    refine le_antisymm (le_ciInf hLower) ?_
    obtain ⟨u, hu⟩ := hLeast.1
    rw [← hu]
    have hClosed : IsClosed {v | (⨅ x : D, contactGap a T g w x.val) ≤ contactGap a T g w v} :=
      isClosed_le continuous_const (continuous_contactGap a T g w)
    exact (closure_minimal (fun v hv => ciInf_le hBdd ⟨v, hv⟩) hClosed) (hDdense u)
  rw [funext hInf]
  exact Measurable.iInf fun u =>
    (ContinuousMap.measurable_eval u.val).sub measurable_const

private theorem isLeast_contactGap_window {a b : ℝ} (hab : a ≤ b) (g : C(ℝ, ℝ))
    (f : C(ℝ, ℝ)) :
    let T : ℝ≥0 := ⟨b - a, sub_nonneg.mpr hab⟩
    IsLeast ((fun t => f t - g t) '' Icc a b) (f a + contactMinimum a T g (window a T f)) := by
  let T : ℝ≥0 := ⟨b - a, sub_nonneg.mpr hab⟩
  let w := window a T f
  change IsLeast _ (f a + contactMinimum a T g w)
  have hLeast := isLeast_contactMinimum a T g w
  have hGap (u : Icc (0 : ℝ) (T : ℝ)) :
      f a + contactGap a T g w u = f (a + u.val) - g (a + u.val) := by
    change f a + (f (a + u.val) - f a - g (a + u.val)) = _
    rw [← add_sub_assoc, add_sub_cancel]
  constructor
  · obtain ⟨u, hu⟩ := hLeast.1
    refine ⟨a + u.val, ⟨le_add_of_nonneg_right u.property.1, ?_⟩, ?_⟩
    · calc
        a + u.val ≤ a + (T : ℝ) := add_le_add_right u.property.2 a
        _ = b := by
          rw [add_comm]
          exact sub_add_cancel b a
    · rw [← hu, hGap]
  · rintro _ ⟨t, ht, rfl⟩
    let u : Icc (0 : ℝ) (T : ℝ) :=
      ⟨t - a, sub_nonneg.mpr ht.1, sub_le_sub_right ht.2 a⟩
    have hu : a + u.val = t := by
      rw [add_comm]
      exact sub_add_cancel t a
    calc
      f a + contactMinimum a T g w ≤ f a + contactGap a T g w u :=
        add_le_add_right (hLeast.2 (mem_range_self u)) _
      _ = f t - g t := by rw [hGap, hu]

end KPZDirectedLandscape.Brownian
