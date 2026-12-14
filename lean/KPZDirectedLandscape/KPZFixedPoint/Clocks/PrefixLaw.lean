module

public import KPZDirectedLandscape.TASEP.Law.Defs
import KPZDirectedLandscape.KPZFixedPoint.Clocks.LabelThinning
import KPZDirectedLandscape.TASEP.Config.Order
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Projection onto a prefix of particle labels

Attempts by retained particles only inspect smaller labels. Attempts by
discarded particles become idle rings in the projected law.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal

namespace KPZDirectedLandscape.KPZFixedPoint

local instance prefixClockListMeasurableSpace : MeasurableSpace (List ℤ) := ⊤

private def clockPrefixConfig {N k : ℕ} (hk : k ≤ N) (y : TASEP.Config N) :
    TASEP.Config k :=
  ⟨y.val ∘ Fin.castLE hk, fun _ _ hab => y.property hab⟩

private theorem prefix_config_attempt {k d : ℕ} (y : TASEP.Config (k + d)) (i : Fin k) :
    clockPrefixConfig (Nat.le_add_right k d) (TASEP.attempt y (i.castAdd d)) =
      TASEP.attempt (clockPrefixConfig (Nat.le_add_right k d) y) i := by
  classical
  let p := clockPrefixConfig (Nat.le_add_right k d) y
  have hvalid : StrictAnti (Function.update y.val (i.castAdd d) (y.val (i.castAdd d) + 1)) ↔
      StrictAnti (Function.update p.val i (p.val i + 1)) := by
    rw [TASEP.tasep_strictAnti_update_right_iff, TASEP.tasep_strictAnti_update_right_iff]
    constructor
    · intro h j hj
      exact h (j.castAdd d) hj
    · intro h j hj
      have hj' : j.val < k := by
        change j.val + 1 = i.val at hj
        omega
      exact h ⟨j.val, hj'⟩ hj
  change clockPrefixConfig _ (TASEP.attempt y _) = TASEP.attempt p i
  unfold TASEP.attempt
  dsimp only
  by_cases h : StrictAnti (Function.update p.val i (p.val i + 1))
  · rw [dite_eq_left h, dite_eq_left (hvalid.mpr h)]
    apply Subtype.ext
    funext j
    by_cases hj : j = i
    · subst j
      change Function.update y.val (i.castAdd d) (y.val (i.castAdd d) + 1) (i.castAdd d) =
        Function.update p.val i (p.val i + 1) i
      rw [Function.update_self, Function.update_self]
      rfl
    · have hji : Fin.castLE (Nat.le_add_right k d) j ≠ i.castAdd d :=
        fun he => hj (Fin.ext (congrArg (fun a : Fin (k + d) => a.val) he))
      simp only [clockPrefixConfig, Function.comp_apply, Function.update_of_ne hj,
        Function.update_of_ne hji]
      rfl
  · rw [dite_eq_right h, dite_eq_right (hvalid.not.mpr h)]

private theorem prefix_config_attempt_discarded {k d : ℕ} (y : TASEP.Config (k + d)) (i : Fin d) :
    clockPrefixConfig (Nat.le_add_right k d) (TASEP.attempt y (i.natAdd k)) =
      clockPrefixConfig (Nat.le_add_right k d) y := by
  classical
  unfold TASEP.attempt
  dsimp only
  split
  · apply Subtype.ext
    funext j
    have hj : Fin.castLE (Nat.le_add_right k d) j ≠ i.natAdd k := by
      intro he
      have he' := congrArg (fun a : Fin (k + d) => a.val) he
      simp only [Fin.val_castLE, Fin.val_natAdd] at he'
      omega
    exact Function.update_of_ne hj _ _
  · rfl

private theorem prefix_operator {k d : ℕ} (f : TASEP.Config k → ℝ≥0∞) :
    clockOperator TASEP.attempt (f ∘ clockPrefixConfig (Nat.le_add_right k d)) =
      ((clockOperator TASEP.attempt + clockIdle d :
        Module.End ℝ≥0∞ (TASEP.Config k → ℝ≥0∞)) f) ∘
        clockPrefixConfig (Nat.le_add_right k d) := by
  funext y
  rw [clockOperator_apply]
  change (∑ i : Fin (k + d), f (clockPrefixConfig _ (TASEP.attempt y i))) =
      clockOperator TASEP.attempt f (clockPrefixConfig _ y) +
        clockIdle d f (clockPrefixConfig _ y)
  rw [← finSumFinEquiv.sum_comp, Fintype.sum_sum_type, clockOperator_apply, clockIdle_apply]
  simp only [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, prefix_config_attempt,
    prefix_config_attempt_discarded, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]

private theorem prefix_law_apply {N k : ℕ} (hk : k ≤ N) (hpos : 0 < k)
    (y : TASEP.Config N) (t : ℝ≥0) (E : Set (TASEP.Config k)) :
    TASEP.law t y (clockPrefixConfig hk ⁻¹' E) = TASEP.law t (clockPrefixConfig hk y) E := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [clock_law_apply_series (by omega : 0 < k + d), clock_law_apply_series hpos]
  have hi : (clockPrefixConfig hk ⁻¹' E).indicator (fun _ => (1 : ℝ≥0∞)) =
      (E.indicator fun _ => 1) ∘ clockPrefixConfig hk := by
    funext x
    rfl
  rw [hi, clockSeries_comp _ _ _ _ _ prefix_operator, clockSeries_add_idle]

theorem law_map_particlePrefix_eq {N M : ℕ} (y : TASEP.Config N) (z : TASEP.Config M)
    (i : Fin N) (j : Fin M) (h : TASEP.particlePrefix y i = TASEP.particlePrefix z j)
    (t : ℝ≥0) :
    (TASEP.law t y).map (fun c => TASEP.particlePrefix c i) =
      (TASEP.law t z).map (fun c => TASEP.particlePrefix c j) := by
  have hij : i.val + 1 = j.val + 1 := by
    simpa only [TASEP.particlePrefix, List.length_ofFn] using congrArg List.length h
  have hi : i.val + 1 ≤ N := by omega
  have hj : i.val + 1 ≤ M := by omega
  have hp : clockPrefixConfig hi y = clockPrefixConfig hj z := by
    apply Subtype.ext
    funext k
    have hki : k.val ≤ i.val := by omega
    have hkj : k.val ≤ j.val := by omega
    have he := congrArg (fun l : List ℤ => l[k.val]?) h
    rw [TASEP.particlePrefix_get y i k.val hki, TASEP.particlePrefix_get z j k.val hkj] at he
    exact Option.some.inj he
  ext E hE
  rw [Measure.map_apply_of_aemeasurable Measurable.of_discrete.aemeasurable hE,
    Measure.map_apply_of_aemeasurable Measurable.of_discrete.aemeasurable hE]
  let q (w : TASEP.Config (i.val + 1)) := List.ofFn w.val
  have hq₁ (w : TASEP.Config N) : TASEP.particlePrefix w i = q (clockPrefixConfig hi w) := rfl
  have hq₂ (w : TASEP.Config M) : TASEP.particlePrefix w j = q (clockPrefixConfig hj w) := by
    apply List.ext_getElem?
    intro k
    unfold TASEP.particlePrefix q
    simp only [List.getElem?_ofFn]
    by_cases hk : k < i.val + 1
    · have hkj : k < j.val + 1 := hij ▸ hk
      rw [dite_eq_left hk, dite_eq_left hkj]
      rfl
    · have hkj : ¬ k < j.val + 1 := hij ▸ hk
      rw [dite_eq_right hk, dite_eq_right hkj]
  simp only [hq₁, hq₂, ← Function.comp_def, Set.preimage_comp]
  rw [prefix_law_apply hi (Nat.succ_pos _), prefix_law_apply hj (Nat.succ_pos _), hp]

end KPZDirectedLandscape.KPZFixedPoint
