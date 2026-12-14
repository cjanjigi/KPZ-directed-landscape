module

public import KPZDirectedLandscape.KPZFixedPoint.Clocks.Occupations
public import KPZDirectedLandscape.KPZFixedPoint.Clocks.SiteClocks
import KPZDirectedLandscape.KPZFixedPoint.Clocks.LabelThinning
import KPZDirectedLandscape.TASEP.Law.Defs2
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Data.Int.Interval

/-!
# Removing the finite clock box

The label chain restricted to destinations in the box has the same
non-idle rings as the site chain. For every fixed attempt count, a large
enough box contains every attempted destination.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace KPZDirectedLandscape.KPZFixedPoint

local instance boxClockListMeasurableSpace : MeasurableSpace (List ℤ) := ⊤

private theorem clock_unique_occupant {N : ℕ} (y : TASEP.Config N) (i : Fin N) :
    ∃! j, y.val j + 1 = y.val i + 1 :=
  ⟨i, rfl, fun j hj => y.property.injective (by omega)⟩

private noncomputable def clockSiteAttempt {N : ℕ} (y : TASEP.Config N) (x : ℤ) :
    TASEP.Config N := by
  classical
  exact if h : ∃! i, y.val i + 1 = x then TASEP.attempt y h.exists.choose else y

private theorem clock_site_attempt_at_label {N : ℕ} (y : TASEP.Config N) (i : Fin N) :
    clockSiteAttempt y (y.val i + 1) = TASEP.attempt y i := by
  classical
  let h := clock_unique_occupant y i
  rw [clockSiteAttempt, dite_eq_left h]
  exact congrArg (TASEP.attempt y) (h.unique h.exists.choose_spec rfl)

private theorem clock_site_attempt_vacant {N : ℕ} (y : TASEP.Config N) (x : ℤ)
    (hx : ¬ ∃ i, y.val i + 1 = x) : clockSiteAttempt y x = y := by
  rw [clockSiteAttempt, dite_eq_right fun h => hx h.exists]

private theorem clock_step_site_attempt {N : ℕ} (y : TASEP.Config N) (c x : ℤ) :
    heightClockStep (particleHeight c y) x = particleHeight c (clockSiteAttempt y x) := by
  by_cases hx : ∃ i, y.val i + 1 = x
  · obtain ⟨i, rfl⟩ := hx
    rw [clock_site_attempt_at_label, heightClockStep_particleHeight_attempt]
  · rw [clock_site_attempt_vacant y x hx]
    exact heightClockStep_particleHeight_of_vacant y c x (fun ⟨i, hi⟩ => hx ⟨i, by omega⟩)

private noncomputable def clockBoxAttempt {N : ℕ} (S : Finset ℤ) (y : TASEP.Config N) (i : Fin N) :
    TASEP.Config N :=
  if y.val i + 1 ∈ S then TASEP.attempt y i else y

private theorem clock_box_operator {N : ℕ} (S : Finset ℤ) (hS : N ≤ S.card) :
    clockOperator (fun y (x : S) => @clockSiteAttempt N y x.val) =
      clockOperator (clockBoxAttempt S) + clockIdle (S.card - N) := by
  classical
  apply LinearMap.ext
  intro f
  funext y
  simp only [LinearMap.add_apply, Pi.add_apply, clockOperator_apply, clockIdle_apply]
  let p (i : Fin N) := y.val i + 1 ∈ S
  let q (x : S) := ∃ i, y.val i + 1 = x.val
  let e : {i // p i} ≃ {x // q x} := Equiv.ofBijective
    (fun i => ⟨⟨y.val i.val + 1, i.property⟩, ⟨i.val, rfl⟩⟩) (by
      constructor
      · intro i j h
        have h' := congrArg (fun x : {x // q x} => x.val.val) h
        change y.val i.val + 1 = y.val j.val + 1 at h'
        exact Subtype.ext (y.property.injective (by omega))
      · rintro ⟨⟨x, hx⟩, i, hi⟩
        change y.val i + 1 = x at hi
        subst x
        exact ⟨⟨i, hx⟩, rfl⟩)
  have he (i : {i // p i}) : (e i).val.val = y.val i.val + 1 := rfl
  have ha :
      (∑ x : {x // q x}, f (clockSiteAttempt y x.val.val)) =
        ∑ i : {i // p i}, f (clockBoxAttempt S y i.val) := by
    rw [← e.sum_comp]
    apply Finset.sum_congr rfl
    intro i _
    rw [he, clock_site_attempt_at_label, clockBoxAttempt, ite_eq_left i.property]
  have hb (i : {i // ¬ p i}) : clockBoxAttempt S y i.val = y :=
    ite_eq_right i.property
  have hc (x : {x // ¬ q x}) : clockSiteAttempt y x.val.val = y :=
    clock_site_attempt_vacant y _ x.property
  have hcard : Fintype.card {i // p i} = Fintype.card {x // q x} := Fintype.card_congr e
  have hcompl : Fintype.card {x // ¬ q x} = Fintype.card {i // ¬ p i} + (S.card - N) := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_compl, Fintype.card_fin,
      Fintype.card_coe, ← hcard]
    have h := Fintype.card_le_of_injective (fun i : {i // p i} => i.val) Subtype.val_injective
    rw [Fintype.card_fin] at h
    omega
  rw [← Fintype.sum_subtype_add_sum_subtype q (fun x => f (clockSiteAttempt y x.val)),
    ← Fintype.sum_subtype_add_sum_subtype p (fun i => f (clockBoxAttempt S y i)), ha]
  simp only [hb, hc, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcompl,
    Nat.cast_add, add_mul, add_assoc]

private theorem clock_evolve_site_fold {N : ℕ} (s : List ℤ) (y : TASEP.Config N) (c : ℤ) :
    heightClockEvolve s (particleHeight c y) = particleHeight c (s.foldl clockSiteAttempt y) := by
  induction s generalizing y with
  | nil => rfl
  | cons x s ih =>
    rw [heightClockEvolve, List.foldl_cons, List.foldl_cons, clock_step_site_attempt]
    exact ih _

private theorem clock_fold_map_val {N : ℕ} {S : Finset ℤ} (s : List S) (y : TASEP.Config N) :
    (s.map Subtype.val).foldl clockSiteAttempt y =
      s.foldl (fun w (x : S) => clockSiteAttempt w x.val) y := by
  induction s generalizing y with
  | nil => rfl
  | cons x s ih => exact ih _

private theorem clock_box_event {N : ℕ} (S : Finset ℤ) (hS : S.Nonempty) (hN : N ≤ S.card)
    (t : ℝ≥0) (y : TASEP.Config N) (c : ℤ) (E : Set (ℤ → ℤ)) :
    heightClockLaw S t {s | heightClockEvolve s (particleHeight c y) ∈ E} =
      clockSeries N t (clockOperator (clockBoxAttempt S))
        ((particleHeight c ⁻¹' E).indicator fun _ => 1) y := by
  classical
  rw [heightClockLaw_apply_series S hS]
  trans clockSeries S.card t (clockOperator fun w (x : S) => clockSiteAttempt w x.val)
      ((particleHeight c ⁻¹' E).indicator fun _ => 1) y
  · unfold clockSeries
    congr 1
    apply tsum_congr
    intro n
    rw [clockOperator_pow_apply, clockOperator_pow_apply]
    congr 1
    apply Finset.sum_congr rfl
    intro a _
    have hfold (s : List ℤ) (l : List S) :
        l.foldl (fun s a => s ++ [a.val]) s = s ++ l.map Subtype.val := by
      induction l generalizing s with
      | nil => simp
      | cons a l ih => simp only [List.foldl_cons, ih, List.map_cons, List.append_assoc,
          List.singleton_append]
    rw [hfold, List.nil_append]
    change (if heightClockEvolve ((List.ofFn a).map Subtype.val) (particleHeight c y) ∈ E
      then (1 : ℝ≥0∞) else 0) = (if particleHeight c
        ((List.ofFn a).foldl (fun w (x : S) => clockSiteAttempt w x.val) y) ∈ E
      then 1 else 0)
    rw [clock_evolve_site_fold, clock_fold_map_val]
  · rw [clock_box_operator S hN]
    conv_lhs => arg 1; rw [← Nat.add_sub_of_le hN]
    rw [clockSeries_add_idle]

private theorem attempt_position_bounds {N : ℕ} (y : TASEP.Config N) (i j : Fin N) :
    y.val j ≤ (TASEP.attempt y i).val j ∧ (TASEP.attempt y i).val j ≤ y.val j + 1 := by
  unfold TASEP.attempt
  dsimp only
  split
  · change y.val j ≤ Function.update y.val i (y.val i + 1) j ∧
        Function.update y.val i (y.val i + 1) j ≤ y.val j + 1
    by_cases h : j = i
    · subst j
      rw [Function.update_self]
      omega
    · rw [Function.update_of_ne h]
      omega
  · exact ⟨le_rfl, by omega⟩

private theorem clock_box_fold_eq {N : ℕ} (n : ℕ) (s : List (Fin N)) (y : TASEP.Config N)
    (hlo : ∀ i, -(n : ℤ) ≤ y.val i + 1)
    (hhi : ∀ i, y.val i + 1 + (s.length : ℤ) ≤ n) :
    s.foldl (clockBoxAttempt (Finset.Icc (-(n : ℤ)) (n : ℤ))) y =
      s.foldl TASEP.attempt y := by
  induction s generalizing y with
  | nil => rfl
  | cons i s ih =>
    have hi : y.val i + 1 ∈ Finset.Icc (-(n : ℤ)) (n : ℤ) := by
      have h := hhi i
      exact Finset.mem_Icc.mpr ⟨hlo i, by omega⟩
    simp only [List.foldl_cons]
    rw [show clockBoxAttempt (Finset.Icc (-(n : ℤ)) (n : ℤ)) y i =
      TASEP.attempt y i from ite_eq_left hi]
    apply ih
    · intro j
      have h := hlo j
      have hstep := (attempt_position_bounds y i j).1
      omega
    · intro j
      have h := hhi j
      have hstep := (attempt_position_bounds y i j).2
      simp only [List.length_cons, Nat.cast_add, Nat.cast_one] at h
      omega

theorem heightClockLaw_box_limit {N m : ℕ} (y : TASEP.Config N) (t : ℝ≥0)
    (c : ℤ) (x b : Fin m → ℤ) :
    Tendsto (fun n : ℕ => (heightClockLaw (Finset.Icc (-(n : ℤ)) (n : ℤ)) t).real
      {s | ∀ i, heightClockEvolve s (particleHeight c y) (x i) ≤ b i}) atTop
      (𝓝 ((TASEP.law t y).real {z | ∀ i, particleHeight c z (x i) ≤ b i})) := by
  classical
  let S (n : ℕ) := Finset.Icc (-(n : ℤ)) (n : ℤ)
  let E : Set (ℤ → ℤ) := {w | ∀ i, w (x i) ≤ b i}
  let P : Set (TASEP.Config N) := particleHeight c ⁻¹' E
  have hS (n : ℕ) : (S n).Nonempty :=
    ⟨0, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
  have hlarge : ∀ᶠ n : ℕ in atTop, N ≤ (S n).card := by
    filter_upwards [eventually_ge_atTop N] with n hn
    rw [show (S n).card = (n + 1) + n by simp only [S, Int.card_Icc]; omega]
    omega
  change Tendsto (fun n => (heightClockLaw (S n) t).real
    {s | heightClockEvolve s (particleHeight c y) ∈ E}) atTop (𝓝 ((TASEP.law t y).real P))
  have heq : ∀ᶠ n : ℕ in atTop, (heightClockLaw (S n) t).real
      {s | heightClockEvolve s (particleHeight c y) ∈ E} =
        (clockSeries N t (clockOperator (clockBoxAttempt (S n)))
          (P.indicator fun _ => 1) y).toReal := by
    filter_upwards [hlarge] with n hn
    rw [measureReal_def, clock_box_event _ (hS n) hn]
  apply Tendsto.congr' (heq.mono fun _ h => h.symm)
  by_cases hN : 0 < N
  · let : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
    let r : ℝ≥0 := (N : ℝ≥0) * t
    let q (k : ℕ) : Measure (Fin k → Fin N) :=
      Measure.pi fun _ => (PMF.uniformOfFintype (Fin N)).toMeasure
    let p (step : TASEP.Config N → Fin N → TASEP.Config N) (k : ℕ) :=
      (poissonMeasure r).real {k} * (q k).real
        ((fun a => (List.ofFn a).foldl step y) ⁻¹' P)
    have hreal (step : TASEP.Config N → Fin N → TASEP.Config N) :
        (clockSeries N t (clockOperator step) (P.indicator fun _ => 1) y).toReal =
          ∑' k, p step k := by
      simpa only [Fintype.card_fin, p, q, r] using clockSeries_indicator_toReal t step y P
    rw [measureReal_def, clock_law_apply_series hN, hreal]
    simp_rw [hreal]
    apply tendsto_tsum_of_dominated_convergence (bound := fun k => (poissonMeasure r).real {k})
    · simpa only [poissonMeasure_real_singleton] using (hasSum_one_poissonMeasure r).summable
    · intro k
      apply tendsto_const_nhds.congr'
      have hlo : ∀ᶠ n : ℕ in atTop, ∀ i : Fin N, -(n : ℤ) ≤ y.val i + 1 := by
        apply eventually_all.mpr
        intro i
        filter_upwards [eventually_ge_atTop (-(y.val i + 1)).toNat] with n hn
        omega
      have hhi : ∀ᶠ n : ℕ in atTop, ∀ i : Fin N, y.val i + 1 + (k : ℤ) ≤ n := by
        apply eventually_all.mpr
        intro i
        filter_upwards [eventually_ge_atTop (y.val i + 1 + (k : ℤ)).toNat] with n hn
        omega
      filter_upwards [hlo, hhi] with n hl hu
      have hmap : (fun a : Fin k → Fin N => (List.ofFn a).foldl (clockBoxAttempt (S n)) y) =
          fun a => (List.ofFn a).foldl TASEP.attempt y := by
        funext a
        exact clock_box_fold_eq n _ y hl (by simpa only [List.length_ofFn] using hu)
      simp only [p, hmap]
    · apply Eventually.of_forall
      intro n k
      dsimp only [p]
      rw [Real.norm_of_nonneg (mul_nonneg measureReal_nonneg measureReal_nonneg)]
      exact mul_le_of_le_one_right measureReal_nonneg (measureReal_le_one)
  · have hzero : N = 0 := by omega
    subst N
    have hK (n : ℕ) : clockOperator (clockBoxAttempt (N := 0) (S n)) = 0 := by
      apply LinearMap.ext
      intro f
      funext y
      simp only [clockOperator_apply, Finset.univ_eq_empty, Finset.sum_empty, LinearMap.zero_apply,
        Pi.zero_apply]
    rw [TASEP.law_of_not_pos hN]
    simp_rw [hK]
    exact tendsto_const_nhds.congr' (Eventually.of_forall fun _ => by
      rw [measureReal_def, Measure.dirac_apply' _ MeasurableSet.of_discrete, clockSeries,
        tsum_eq_single 0]
      · simp only [Nat.cast_zero, neg_zero, zero_mul, Real.exp_zero, ENNReal.ofReal_one, pow_zero,
          Module.End.one_apply, clockWeight, Nat.factorial_zero, Nat.cast_one, div_one, one_mul]
        rfl
      · intro k hk
        rw [zero_pow hk, LinearMap.zero_apply, Pi.zero_apply, mul_zero])

end KPZDirectedLandscape.KPZFixedPoint
