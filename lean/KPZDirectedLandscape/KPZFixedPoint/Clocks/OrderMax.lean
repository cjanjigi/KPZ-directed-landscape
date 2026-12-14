module

public import KPZDirectedLandscape.KPZFixedPoint.Clocks.PeakUpdates
import Mathlib.Algebra.Order.Group.MinMax

/-!
# Order and maximum under common clocks

The updated value is a maximum of three translated coordinates. This gives
both order preservation and the local maximum identity.
-/

public section

namespace KPZDirectedLandscape.KPZFixedPoint

private theorem abs_sub_max_eq_one (f g : ℤ → ℤ)
    (hf : ∀ x, |f (x + 1) - f x| = 1) (hg : ∀ x, |g (x + 1) - g x| = 1)
    (hp : ∀ x, f x % 2 = g x % 2) (x : ℤ) :
    |max (f (x + 1)) (g (x + 1)) - max (f x) (g x)| = 1 := by
  have hb := abs_max_sub_max_le_max (f (x + 1)) (g (x + 1)) (f x) (g x)
  rw [hf, hg, max_self] at hb
  have hstep := (abs_eq (show (0 : ℤ) ≤ 1 by decide)).mp (hf x)
  have parity (z : ℤ) : max (f z) (g z) % 2 = f z % 2 := by
    rcases le_total (f z) (g z) with h | h
    · rw [max_eq_right h, hp]
    · rw [max_eq_left h]
  have hpar₀ := parity x
  have hpar₁ := parity (x + 1)
  have hne : max (f (x + 1)) (g (x + 1)) - max (f x) (g x) ≠ 0 := by
    omega
  have hu := (abs_le.mp hb).2
  have hl := (abs_le.mp hb).1
  apply (abs_eq (show (0 : ℤ) ≤ 1 by decide)).mpr
  omega

private theorem clock_step_mono (f g : ℤ → ℤ) (x : ℤ)
    (hf : ∀ z, |f (z + 1) - f z| = 1) (hg : ∀ z, |g (z + 1) - g z| = 1)
    (h : ∀ z, f z ≤ g z) (z : ℤ) :
    heightClockStep f x z ≤ heightClockStep g x z := by
  by_cases hz : z = x
  · subst z
    rw [heightClockStep_self_eq_max f x hf, heightClockStep_self_eq_max g x hg]
    exact max_le_max (sub_le_sub_right (h x) 2)
      (max_le_max (sub_le_sub_right (h (x - 1)) 1) (sub_le_sub_right (h (x + 1)) 1))
  · simpa only [heightClockStep_ne f hz, heightClockStep_ne g hz] using h z

private theorem clock_step_max (f g : ℤ → ℤ) (x : ℤ)
    (hf : ∀ z, |f (z + 1) - f z| = 1) (hg : ∀ z, |g (z + 1) - g z| = 1)
    (hp : ∀ z, f z % 2 = g z % 2) :
    heightClockStep (fun z => max (f z) (g z)) x =
      fun z => max (heightClockStep f x z) (heightClockStep g x z) := by
  funext z
  by_cases hz : z = x
  · subst z
    rw [heightClockStep_self_eq_max _ x (abs_sub_max_eq_one f g hf hg hp),
      heightClockStep_self_eq_max f x hf, heightClockStep_self_eq_max g x hg]
    simp only [sub_eq_add_neg, ← max_add_add_right]
    simp only [max_assoc, max_left_comm, max_comm]
  · simp only [heightClockStep_ne _ hz]

theorem heightClockEvolve_order_max (s : List ℤ) (f g : ℤ → ℤ)
    (hf : ∀ x, |f (x + 1) - f x| = 1) (hg : ∀ x, |g (x + 1) - g x| = 1)
    (hp : ∀ x, f x % 2 = g x % 2) :
    ((∀ x, f x ≤ g x) → ∀ x, heightClockEvolve s f x ≤ heightClockEvolve s g x) ∧
    heightClockEvolve s (fun x => max (f x) (g x)) =
      fun x => max (heightClockEvolve s f x) (heightClockEvolve s g x) := by
  induction s generalizing f g with
  | nil => exact ⟨fun h => h, rfl⟩
  | cons x s ih =>
    have hpar (z : ℤ) : heightClockStep f x z % 2 = heightClockStep g x z % 2 := by
      simpa only [heightClockStep_mod_two] using hp z
    have h := ih (heightClockStep f x) (heightClockStep g x)
      (heightClockStep_abs_sub f x hf) (heightClockStep_abs_sub g x hg) hpar
    constructor
    · intro hfg
      exact h.1 (clock_step_mono f g x hf hg hfg)
    · simpa only [heightClockEvolve, List.foldl_cons, clock_step_max f g x hf hg hp]
        using h.2

end KPZDirectedLandscape.KPZFixedPoint
