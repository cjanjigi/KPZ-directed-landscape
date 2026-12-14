module

public import KPZDirectedLandscape.KPZFixedPoint.Order.ConeOrder
public import KPZDirectedLandscape.KPZFixedPoint.Clocks.BoxRemoval
public import KPZDirectedLandscape.TASEP.Height.Defs2
import KPZDirectedLandscape.KPZFixedPoint.Clocks.PrefixLaw
import KPZDirectedLandscape.TASEP.Law.Mass
import KPZDirectedLandscape.TASEP.Law.Defs2
import KPZDirectedLandscape.TASEP.Config.Order
import KPZDirectedLandscape.TASEP.Pack.LatticeHeight2
import Mathlib.Algebra.BigOperators.Fin

/-! Translate the particle frame and fill the interval down to a common left boundary. -/

@[expose] public section

open MeasureTheory Set
open scoped BigOperators ENNReal NNReal

namespace KPZDirectedLandscape.KPZFixedPoint

open TASEP

local instance orderListMeasurableSpace : MeasurableSpace (List ℤ) := ⊤

noncomputable def orderShiftConfig {N : ℕ} (a : ℤ) (y : Config N) : Config N :=
  ⟨fun i => a + y.val i, fun i j hij => by have h := y.property hij; dsimp; omega⟩

private theorem shift_attempt {N : ℕ} (a : ℤ) (y : Config N) (i : Fin N) :
    attempt (orderShiftConfig a y) i = orderShiftConfig a (attempt y i) := by
  classical
  have he : Function.update (orderShiftConfig a y).val i ((orderShiftConfig a y).val i + 1) =
      fun j => a + Function.update y.val i (y.val i + 1) j := by
    funext j
    by_cases hj : j = i
    · subst j
      simp [orderShiftConfig, add_assoc]
    · simp [orderShiftConfig, hj]
  have hanti : StrictAnti (fun j => a + Function.update y.val i (y.val i + 1) j) ↔
      StrictAnti (Function.update y.val i (y.val i + 1)) := by
    simp only [StrictAnti, add_lt_add_iff_left]
  simp only [attempt, he]
  split
  · rw [dite_eq_left (hanti.mp ‹_›)]
    rfl
  · rw [dite_eq_right (fun h => ‹¬ _› (hanti.mpr h))]

theorem orderLaw_shift {N : ℕ} (a : ℤ) (y : Config N) (t : ℝ≥0)
    (E : Set (Config N)) :
    law t (orderShiftConfig a y) E = law t y (orderShiftConfig a ⁻¹' E) := by
  have hfold (s : List (Fin N)) (w : Config N) :
      s.foldl attempt (orderShiftConfig a w) = orderShiftConfig a (s.foldl attempt w) := by
    induction s generalizing w with
    | nil => rfl
    | cons i s ih => simpa only [List.foldl_cons, shift_attempt] using ih (attempt w i)
  by_cases hN : 0 < N
  · rw [law_apply_of_pos hN t _ MeasurableSet.of_discrete,
      law_apply_of_pos hN t _ MeasurableSet.of_discrete]
    simp only [hfold, ← Function.comp_def, preimage_comp]
  · rw [law_of_not_pos hN, law_of_not_pos hN, Measure.dirac_apply' _ MeasurableSet.of_discrete,
      Measure.dirac_apply' _ MeasurableSet.of_discrete]
    rfl

/-- Append a consecutive interval of occupied sites to the left of the original labels. -/
noncomputable def orderAppend {N : ℕ} (y : Config N) (s L : ℤ)
    (hy : ∀ i, s ≤ y.val i) : Config (N + (s - L).toNat) := by
  let v : Fin (N + (s - L).toNat) → ℤ :=
    Fin.append y.val (fun i => s - (i.val : ℤ) - 1)
  refine ⟨v, ?_⟩
  intro i j hij
  induction i using Fin.addCases <;> induction j using Fin.addCases
  all_goals simp only [v, Fin.append_left, Fin.append_right] at *
  · exact y.property (by simpa only [Fin.lt_def, Fin.val_castAdd] using hij)
  · have := hy ‹Fin N›
    omega
  · simp only [Fin.lt_def, Fin.val_castAdd, Fin.val_natAdd] at hij
    omega
  · simp only [Fin.lt_def, Fin.val_natAdd] at hij
    omega

theorem orderAppend_val {N : ℕ} (y : Config N) (s L : ℤ)
    (hy : ∀ i, s ≤ y.val i) (i : Fin N) :
    (orderAppend y s L hy).val (i.castAdd (s - L).toNat) = y.val i := by
  change Fin.append y.val (fun k : Fin (s - L).toNat => s - (k.val : ℤ) - 1)
    (i.castAdd (s - L).toNat) = y.val i
  exact Fin.append_left _ _ _

private theorem count_append {N D : ℕ} (y : Fin N → ℤ) (w : Fin D → ℤ) (z : ℤ) :
    (Finset.univ.filter (fun i => Fin.append y w i < z)).card =
      (Finset.univ.filter (fun i => y i < z)).card +
      (Finset.univ.filter (fun i => w i < z)).card := by
  classical
  simp only [Finset.card_filter, Fin.sum_univ_add, Fin.append_left, Fin.append_right]

private theorem count_interval (s L z : ℤ) :
    (Finset.univ.filter (fun i : Fin (s - L).toNat => s - (i.val : ℤ) - 1 < z)).card =
      (Finset.Ico L (min s z)).card := by
  classical
  apply Finset.card_bij (fun i _ => s - (i.val : ℤ) - 1)
  · intro i hi
    have him := (Finset.mem_filter.mp hi).2
    have hil := i.isLt
    exact Finset.mem_Ico.mpr ⟨by omega, lt_min (by omega) him⟩
  · intro i _ j _ hij
    apply Fin.ext
    omega
  · intro w hw
    obtain ⟨hl, hr⟩ := Finset.mem_Ico.mp hw
    obtain ⟨hs, hz⟩ := lt_min_iff.mp hr
    let i : Fin (s - L).toNat := ⟨(s - w - 1).toNat, by omega⟩
    have he : s - (i.val : ℤ) - 1 = w := by dsimp [i]; omega
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he.symm ▸ hz⟩, he⟩

theorem orderLaw_append_gap {N m : ℕ} (y : Config N) (s L : ℤ) (hy : ∀ i, s ≤ y.val i)
    (x : Fin m → ℤ) (j : Fin m → Fin N) (t : ℝ≥0) :
    law t (orderAppend y s L hy)
        {w | ∀ i, x i ≤ w.val ((j i).castAdd (s - L).toNat)} =
      law t y {w | ∀ i, x i ≤ w.val (j i)} := by
  by_cases hN : 0 < N
  · let n : Fin N := ⟨N - 1, by omega⟩
    have hn (i : Fin m) : (j i).val ≤ n.val := by dsimp [n]; omega
    have hp : particlePrefix (orderAppend y s L hy) (n.castAdd (s - L).toNat) =
        particlePrefix y n := by
      apply List.ext_getElem?
      intro k
      by_cases hk : k ≤ n.val
      · rw [particlePrefix_get y n k hk, particlePrefix_get (orderAppend y s L hy)
          (n.castAdd (s - L).toNat) k hk]
        exact congrArg some (orderAppend_val y s L hy ⟨k, by dsimp [n] at hk; omega⟩)
      · rw [List.getElem?_eq_none, List.getElem?_eq_none]
        all_goals simpa [particlePrefix] using (Nat.lt_of_not_ge hk)
    have he := law_map_particlePrefix_eq _ _ _ _ hp t
    let E : Set (List ℤ) := {w | ∀ i, x i ≤ (w[(j i).val]?).getD 0}
    have he' := congrArg (fun μ : Measure (List ℤ) => μ E) he
    rw [Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete,
      Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete] at he'
    have hp₁ : (fun c => particlePrefix c (n.castAdd (s - L).toNat)) ⁻¹' E =
        {w : Config (N + (s - L).toNat) | ∀ i, x i ≤ w.val ((j i).castAdd (s - L).toNat)} := by
      ext w
      simp only [Set.mem_preimage, E, Set.mem_ofPred_eq]
      have hget (i : Fin m) : (particlePrefix w (n.castAdd (s - L).toNat))[(j i).val]? =
          some (w.val ((j i).castAdd (s - L).toNat)) :=
        particlePrefix_get w _ _ (hn i)
      simp only [hget, Option.getD_some]
    have hp₂ : (fun c => particlePrefix c n) ⁻¹' E = {w : Config N | ∀ i, x i ≤ w.val (j i)} := by
      ext w
      simp only [Set.mem_preimage, E, Set.mem_ofPred_eq]
      have hget (i : Fin m) : (particlePrefix w n)[(j i).val]? = some (w.val (j i)) :=
        particlePrefix_get w n _ (hn i)
      simp only [hget, Option.getD_some]
    rwa [hp₁, hp₂] at he'
  · have hm : IsEmpty (Fin m) := ⟨fun i => by have := (j i).isLt; omega⟩
    have he {K : ℕ} (k : Fin m → Fin K) :
        {w : Config K | ∀ i, x i ≤ w.val (k i)} = Set.univ := by
      ext w
      exact iff_of_true (fun i => (hm.false i).elim) trivial
    let := law_isProbabilityMeasure t y
    let := law_isProbabilityMeasure t (orderAppend y s L hy)
    simp only [he, measure_univ]

/-- The first retained particle site, in global coordinates. -/
noncomputable def orderStart (h : FiniteWedge) (ε : Positive) : ℤ :=
  orderAnchor h ε + packedLeft (packedWedge h) ε

theorem orderPackedConfig_ge_start (h : FiniteWedge) (ε : Positive)
    (i : Fin (packedSites (packedWedge h) ε).card) :
    orderStart h ε ≤
      (orderShiftConfig (orderAnchor h ε) (configOfSites (packedSites (packedWedge h) ε))).val i :=
  by
    have hi := ((mem_packedSites _ _ _).mp (configOfSites_mem _ i)).1.1
    change orderAnchor h ε + _ ≤ orderAnchor h ε + _
    omega

/-- Initial configuration in the common frame, with packed left extension. -/
noncomputable def orderAligned (h : FiniteWedge) (ε : Positive) (L : ℤ) :
    Config ((packedSites (packedWedge h) ε).card + (orderStart h ε - L).toNat) :=
  orderAppend (orderShiftConfig (orderAnchor h ε) (configOfSites (packedSites (packedWedge h) ε)))
    (orderStart h ε) L (orderPackedConfig_ge_start h ε)

/-- Choosing this intercept preserves the packed height above the common cutoff. -/
noncomputable def orderIntercept (h : FiniteWedge) (ε : Positive) (L : ℤ) : ℤ :=
  packedHeightOffset (packedWedge h) ε + orderAnchor h ε + orderLift h ε -
    2 * ((orderStart h ε - L).toNat : ℤ)

private theorem count_configOfSites (s : Finset ℤ) (z : ℤ) :
    (Finset.univ.filter (fun i => (configOfSites s).val i < z)).card =
      (s.filter (fun w => w < z)).card := by
  classical
  apply Finset.card_bij (fun i _ => (configOfSites s).val i)
  · intro i hi
    exact Finset.mem_filter.mpr ⟨configOfSites_mem _ _, (Finset.mem_filter.mp hi).2⟩
  · exact fun _ _ _ _ he => (configOfSites s).property.injective he
  · intro w hw
    have hs : w ∈ Set.range (configOfSites s).val := by
      rw [range_configOfSites]
      exact (Finset.mem_filter.mp hw).1
    obtain ⟨i, hi⟩ := hs
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi.symm ▸ (Finset.mem_filter.mp hw).2⟩, hi⟩

private theorem packed_left_affine {k : ℕ} (p : PackedWedge k) (ε : Positive)
    (w : ℤ) (hw : w ≤ packedLeft p ε) :
    packedInitialHeight p ε w = packedInitialHeight p ε (packedLeft p ε) + w - packedLeft p ε := by
  let s := packedLeft p ε
  obtain ⟨i, hi⟩ := packedInitialHeight_exists_cone p ε w
  obtain ⟨j, hj⟩ := packedInitialHeight_exists_cone p ε s
  have hcone (l : Fin (k + 1)) :
      -(w - latticePeak p ε l) = |w - latticePeak p ε l| ∧
        -(s - latticePeak p ε l) = |s - latticePeak p ε l| := by
    have hl := (packedLeft_lt_last p ε).le.trans (latticePeak_last_le p ε l)
    exact ⟨(abs_of_nonpos (by omega)).symm, (abs_of_nonpos (by omega)).symm⟩
  have hu := packed_cone_le_initialHeight p ε s i
  have hd := packed_cone_le_initialHeight p ε w j
  rw [← (hcone i).1] at hi
  rw [← (hcone j).2] at hj
  rw [← (hcone i).2] at hu
  rw [← (hcone j).1] at hd
  change packedInitialHeight p ε w = packedInitialHeight p ε s + w - s
  omega

theorem orderAligned_height (h : FiniteWedge) (ε : Positive) (L : ℤ)
    (hL : L ≤ orderStart h ε) (z : ℤ) :
    particleHeight (orderIntercept h ε L) (orderAligned h ε L) z =
      orderPackedProfile h ε (max L z) + (max L z - z) := by
  classical
  let p := packedWedge h
  let a := orderAnchor h ε
  let s := orderStart h ε
  let d := (s - L).toNat
  have hd : (d : ℤ) = s - L := Int.toNat_of_nonneg (sub_nonneg.mpr hL)
  have hc : (Finset.univ.filter (fun i => a + (configOfSites (packedSites p ε)).val i < z)).card =
      ((packedSites p ε).filter (fun w => w < z - a)).card := by
    rw [← count_configOfSites]
    congr 1
    exact Finset.filter_congr (fun _ _ => by omega)
  unfold particleHeight
  change _ - z + 2 * ((Finset.univ.filter
      (fun i => Fin.append (fun j => a + (configOfSites (packedSites p ε)).val j)
        (fun j : Fin d => s - (j.val : ℤ) - 1) i < z)).card : ℤ) = _
  rw [count_append, hc, count_interval]
  push_cast
  change packedHeightOffset p ε + a + orderLift h ε - 2 * (d : ℤ) - z +
    2 * (((packedSites p ε).filter (fun w => w < z - a)).card +
      ((Finset.Ico L (min s z)).card : ℤ)) = _
  unfold orderPackedProfile
  change _ = packedInitialHeight p ε (max L z - a) + orderLift h ε + (max L z - z)
  have hs : s = a + packedLeft p ε := rfl
  by_cases hz : s ≤ z
  · rw [min_eq_left hz, max_eq_right (hL.trans hz), Int.card_Ico_of_le _ _ hL, hd,
      packedInitialHeight_eq_count p ε _ (by omega)]
    omega
  · have hempty : ((packedSites p ε).filter (fun w => w < z - a)) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro w hw
      obtain ⟨hm, hw⟩ := Finset.mem_filter.mp hw
      have hw' := ((mem_packedSites p ε w).mp hm).1.1
      omega
    rw [hempty, Finset.card_empty, Nat.cast_zero, zero_add, min_eq_right (by omega),
      packed_left_affine p ε _ (by omega), packedHeightOffset, hd]
    by_cases hlz : L ≤ z
    · rw [max_eq_right hlz, Int.card_Ico_of_le _ _ hlz]
      omega
    · rw [max_eq_left (by omega), Int.card_Ico]
      have hh : (z - L).toNat = 0 := by omega
      rw [hh, Nat.cast_zero]
      omega

end KPZDirectedLandscape.KPZFixedPoint
