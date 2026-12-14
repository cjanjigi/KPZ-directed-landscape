module

public import KPZDirectedLandscape.TASEP.Config.Attempt
public import KPZDirectedLandscape.KPZFixedPoint.Clocks.PeakUpdates
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.Finset.Card

/-!
# Occupations and peak updates

In the particle height, the edge from (z) to (z+1) rises exactly when
(z) is occupied. Consequently the clock at (x) attempts the jump from
(x-1) to (x).
-/

@[expose] public section

namespace KPZDirectedLandscape.KPZFixedPoint

/-- Height in the frame (c-z), with one increment of two for each particle to the left. -/
noncomputable def particleHeight {N : ℕ} (c : ℤ) (y : TASEP.Config N) (z : ℤ) : ℤ :=
  c - z + 2 * ((Finset.univ.filter fun i => y.val i < z).card : ℤ)

private theorem particle_height_adjacent {N : ℕ} (y : TASEP.Config N) (c z : ℤ) :
    particleHeight c y (z + 1) = particleHeight c y z +
      (if ∃ i, y.val i = z then 1 else -1) := by
  classical
  unfold particleHeight
  split
  · rename_i h
    obtain ⟨i, hi⟩ := h
    have hfilter : (Finset.univ.filter fun j => y.val j < z + 1) =
        insert i (Finset.univ.filter fun j => y.val j < z) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      constructor
      · intro hj
        rcases lt_or_ge (y.val j) z with hl | hr
        · exact Or.inr hl
        · exact Or.inl (y.property.injective (by omega))
      · rintro (rfl | hj) <;> omega
    rw [hfilter, Finset.card_insert_of_notMem (by simp [hi])]
    push_cast
    omega
  · rename_i h
    have hfilter : (Finset.univ.filter fun j => y.val j < z + 1) =
        (Finset.univ.filter fun j => y.val j < z) := by
      ext j
      have hj : y.val j ≠ z := fun hj => h ⟨j, hj⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      omega
    rw [hfilter]
    omega

private theorem particle_height_peak_iff {N : ℕ} (y : TASEP.Config N) (c x : ℤ) :
    (particleHeight c y (x - 1) = particleHeight c y x - 1 ∧
        particleHeight c y (x + 1) = particleHeight c y x - 1) ↔
      (∃ i, y.val i = x - 1) ∧ ¬ ∃ i, y.val i = x := by
  classical
  have hl := particle_height_adjacent y c (x - 1)
  have hr := particle_height_adjacent y c x
  rw [show x - 1 + 1 = x by omega] at hl
  by_cases h₁ : ∃ i, y.val i = x - 1 <;> by_cases h₂ : ∃ i, y.val i = x <;>
    simp only [h₁, h₂, ite_true, ite_false, not_true_eq_false, not_false_eq_true,
      and_true, and_false, iff_true, iff_false] at hl hr ⊢ <;> omega

private theorem particle_update_strictAnti_iff {N : ℕ} (y : TASEP.Config N) (i : Fin N) :
    StrictAnti (Function.update y.val i (y.val i + 1)) ↔ ¬ ∃ j, y.val j = y.val i + 1 := by
  constructor
  · intro h
    rintro ⟨j, hj⟩
    have hji : j ≠ i := by
      rintro rfl
      omega
    have he := h.injective (show Function.update y.val i (y.val i + 1) j =
        Function.update y.val i (y.val i + 1) i by
      rw [Function.update_of_ne hji, Function.update_self, hj])
    exact hji he
  · intro h a b hab
    by_cases ha : a = i
    · subst a
      rw [Function.update_self, Function.update_of_ne hab.ne.symm]
      have hlt := y.property hab
      omega
    · rw [Function.update_of_ne ha]
      by_cases hb : b = i
      · subst b
        rw [Function.update_self]
        have hlt := y.property hab
        have hne : y.val a ≠ y.val i + 1 := fun he => h ⟨a, he⟩
        omega
      · rw [Function.update_of_ne hb]
        exact y.property hab

private theorem particle_height_update {N : ℕ} (y : TASEP.Config N) (i : Fin N)
    (h : StrictAnti (Function.update y.val i (y.val i + 1))) (c : ℤ) :
    particleHeight c ⟨Function.update y.val i (y.val i + 1), h⟩ =
      Function.update (particleHeight c y) (y.val i + 1) (particleHeight c y (y.val i + 1) - 2) := by
  classical
  funext z
  unfold particleHeight
  by_cases hz : z = y.val i + 1
  · subst z
    rw [Function.update_self]
    have hfilter : (Finset.univ.filter fun j => Function.update y.val i (y.val i + 1) j <
        y.val i + 1) = (Finset.univ.filter fun j => y.val j < y.val i + 1).erase i := by
      ext j
      by_cases hj : j = i
      · subst j
        simp
      · simp [hj]
    rw [hfilter, Finset.card_erase_of_mem (by simp)]
    have hi : 0 < (Finset.univ.filter fun j => y.val j < y.val i + 1).card := by
      apply Finset.card_pos.mpr
      exact ⟨i, by simp⟩
    omega
  · rw [Function.update_of_ne hz]
    have hfilter : (Finset.univ.filter fun j => Function.update y.val i (y.val i + 1) j < z) =
        (Finset.univ.filter fun j => y.val j < z) := by
      ext j
      by_cases hj : j = i
      · subst j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.update_self]
        omega
      · simp [hj]
    rw [hfilter]

theorem heightClockStep_particleHeight_attempt {N : ℕ} (y : TASEP.Config N) (c : ℤ)
    (i : Fin N) :
    heightClockStep (particleHeight c y) (y.val i + 1) = particleHeight c (TASEP.attempt y i) := by
  classical
  have hleft : ∃ j, y.val j = y.val i + 1 - 1 := ⟨i, by omega⟩
  have hpeak := particle_height_peak_iff y c (y.val i + 1)
  unfold heightClockStep TASEP.attempt
  dsimp only
  by_cases h : StrictAnti (Function.update y.val i (y.val i + 1))
  · rw [ite_eq_left (hpeak.mpr ⟨hleft, (particle_update_strictAnti_iff y i).mp h⟩), dite_eq_left h]
    exact (particle_height_update y i h c).symm
  · have hn := fun hp => h ((particle_update_strictAnti_iff y i).mpr (hpeak.mp hp).2)
    rw [ite_eq_right hn, dite_eq_right h]

theorem heightClockStep_particleHeight_of_vacant {N : ℕ} (y : TASEP.Config N) (c x : ℤ)
    (h : ¬ ∃ i, y.val i = x - 1) :
    heightClockStep (particleHeight c y) x = particleHeight c y := by
  rw [heightClockStep, ite_eq_right fun hp => h ((particle_height_peak_iff y c x).mp hp).1]

end KPZDirectedLandscape.KPZFixedPoint
