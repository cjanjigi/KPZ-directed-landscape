module

public import Mathlib.Algebra.Order.Ring.Abs
public import Mathlib.Data.Int.Basic
public import Mathlib.Logic.Function.Basic

/-!
# Peak clocks

A site clock lowers a peak by two. An update preserves the unit increments
and the parity at each site.
-/

@[expose] public section

namespace KPZDirectedLandscape.KPZFixedPoint

/-- Apply the clock at one site to an integer height profile. -/
def heightClockStep (f : ℤ → ℤ) (x : ℤ) : ℤ → ℤ :=
  if f (x - 1) = f x - 1 ∧ f (x + 1) = f x - 1 then
    Function.update f x (f x - 2) else f

/-- Apply the clocks in their listed order. -/
def heightClockEvolve (s : List ℤ) (f : ℤ → ℤ) : ℤ → ℤ :=
  s.foldl heightClockStep f

theorem heightClockStep_ne (f : ℤ → ℤ) {x z : ℤ} (hz : z ≠ x) :
    heightClockStep f x z = f z := by
  unfold heightClockStep
  split
  · exact Function.update_of_ne hz _ _
  · rfl

theorem heightClockStep_mod_two (f : ℤ → ℤ) (x z : ℤ) :
    heightClockStep f x z % 2 = f z % 2 := by
  by_cases hz : z = x
  · subst z
    unfold heightClockStep
    split
    · rw [Function.update_self]
      omega
    · rfl
  · rw [heightClockStep_ne f hz]

theorem heightClockStep_abs_sub (f : ℤ → ℤ) (x : ℤ)
    (hf : ∀ z, |f (z + 1) - f z| = 1) (z : ℤ) :
    |heightClockStep f x (z + 1) - heightClockStep f x z| = 1 := by
  unfold heightClockStep
  split
  · rename_i h
    by_cases hz : z = x
    · subst z
      rw [Function.update_of_ne (by omega : x + 1 ≠ x), Function.update_self, h.2]
      simp only [show f x - 1 - (f x - 2) = 1 by omega, abs_one]
    · by_cases hzx : z + 1 = x
      · rw [Function.update_of_ne hz, hzx, Function.update_self,
          show z = x - 1 by omega, h.1]
        simp only [show f x - 2 - (f x - 1) = -1 by omega, abs_neg, abs_one]
      · rw [Function.update_of_ne hz, Function.update_of_ne hzx]
        exact hf z
  · exact hf z

theorem heightClockStep_self_eq_max (f : ℤ → ℤ) (x : ℤ)
    (hf : ∀ z, |f (z + 1) - f z| = 1) :
    heightClockStep f x x = max (f x - 2) (max (f (x - 1) - 1) (f (x + 1) - 1)) := by
  have hl := abs_eq (show (0 : ℤ) ≤ 1 by decide) |>.mp (hf (x - 1))
  have hr := abs_eq (show (0 : ℤ) ≤ 1 by decide) |>.mp (hf x)
  rw [show x - 1 + 1 = x by omega] at hl
  unfold heightClockStep
  split
  · rename_i h
    rw [Function.update_self, h.1, h.2]
    simp only [show f x - 1 - 1 = f x - 2 by omega, max_self]
  · rename_i h
    rcases hl with hl | hl <;> rcases hr with hr | hr
    · rw [max_eq_right (show f (x - 1) - 1 ≤ f (x + 1) - 1 by omega),
        max_eq_right (show f x - 2 ≤ f (x + 1) - 1 by omega)]
      omega
    · exact (h ⟨by omega, by omega⟩).elim
    · rw [max_eq_right (show f (x - 1) - 1 ≤ f (x + 1) - 1 by omega),
        max_eq_right (show f x - 2 ≤ f (x + 1) - 1 by omega)]
      omega
    · rw [max_eq_left (show f (x + 1) - 1 ≤ f (x - 1) - 1 by omega),
        max_eq_right (show f x - 2 ≤ f (x - 1) - 1 by omega)]
      omega

end KPZDirectedLandscape.KPZFixedPoint
