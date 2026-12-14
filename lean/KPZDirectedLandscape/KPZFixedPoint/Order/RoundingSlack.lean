module

public import KPZDirectedLandscape.KPZFixedPoint.Order.AlignedParticles
import KPZDirectedLandscape.KPZFixedPoint.Clocks.OrderMax
import KPZDirectedLandscape.TASEP.Height.Counts
import KPZDirectedLandscape.TASEP.Height.Counts2
import KPZDirectedLandscape.TASEP.Law.Mass
import Mathlib.Algebra.Order.Floor.Ring

/-! Box marginals at the packed observations and the deterministic threshold slack. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace KPZDirectedLandscape.KPZFixedPoint

open TASEP

local instance orderSlackListSpace : MeasurableSpace (List ℤ) := ⊤

noncomputable def orderCenter (ε r : Positive) : ℝ := r.val / (ε.val * Real.sqrt ε.val)

noncomputable def orderClockTime (ε r : Positive) : ℝ≥0 :=
  ⟨2 * r.val / (ε.val * Real.sqrt ε.val),
    div_nonneg (mul_nonneg (by norm_num) r.property.le)
      (mul_nonneg ε.property.le (Real.sqrt_nonneg _))⟩

noncomputable def orderObs (h : FiniteWedge) (ε : Positive) (x : ℝ) : ℤ :=
  orderAnchor h ε + latticeObservation (packedWedge h) ε (x - h.sites.max' h.nonempty)

noncomputable def orderScaled (h : FiniteWedge) (ε r : Positive) (u : ℤ) : ℝ :=
  Real.sqrt ε.val * ((u : ℝ) - orderLift h ε + orderCenter ε r)

noncomputable def orderBoxProfile (h : FiniteWedge) (ε : Positive) (L : ℤ) : ℤ → ℤ :=
  particleHeight (orderIntercept h ε L) (orderAligned h ε L)

noncomputable def orderBoxEvent {m : ℕ} (h : FiniteWedge) (ε r : Positive) (L : ℤ)
    (ξ b : Fin m → ℝ) : Set (List ℤ) :=
  {s | ∀ i, orderScaled h ε r (heightClockEvolve s (orderBoxProfile h ε L)
    (orderObs h ε (ξ i))) ≤ b i}

noncomputable def orderBoxLaw (ε r : Positive) (n : ℕ) : Measure (List ℤ) :=
  heightClockLaw (Finset.Icc (-(n : ℤ)) (n : ℤ)) (orderClockTime ε r)

theorem orderBoxLaw_probability (ε r : Positive) (n : ℕ) :
    IsProbabilityMeasure (orderBoxLaw ε r n) := by
  classical
  let S := Finset.Icc (-(n : ℤ)) (n : ℤ)
  have hS : S.Nonempty := ⟨0, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
  let : Nonempty S := ⟨⟨hS.choose, hS.choose_spec⟩⟩
  refine ⟨?_⟩
  rw [orderBoxLaw, heightClockLaw, dite_eq_left hS, Measure.sum_apply _ MeasurableSet.univ]
  simp only [Measure.smul_apply, smul_eq_mul, measure_univ, mul_one]
  simp_rw [poissonMeasure_singleton]
  apply HasSum.tsum_eq
  apply ENNReal.hasSum_coe.mpr
  simpa only [Real.toNNReal_one] using
    (hasSum_one_poissonMeasure _).toNNReal (fun _ => by positivity)

private theorem scaled_le_iff (h : FiniteWedge) (ε r : Positive) (u : ℤ) (b : ℝ) :
    orderScaled h ε r u ≤ b ↔
      u ≤ ⌊b / Real.sqrt ε.val + orderLift h ε - orderCenter ε r⌋ := by
  unfold orderScaled
  rw [mul_comm, ← le_div_iff₀ (Real.sqrt_pos_of_pos ε.property), Int.le_floor]
  constructor <;> intro hh <;> linarith only [hh]

theorem orderBox_cdf_limit {m : ℕ} (h : FiniteWedge) (ε r : Positive) (L : ℤ)
    (ξ b : Fin m → ℝ)
    (j : Fin m → Fin (packedSites (packedWedge h) ε).card)
    (hj : ∀ i, ((j i).val : ℤ) + 1 =
      observationLabel (packedWedge h) ε r (ξ i - h.sites.max' h.nonempty) (b i)) :
    Tendsto (fun n => (orderBoxLaw ε r n).real (orderBoxEvent h ε r L ξ b)) atTop
      (𝓝 (packedCdf (packedWedge h) ε r (fun i => ξ i - h.sites.max' h.nonempty) b)) := by
  classical
  let p := packedWedge h
  let a := orderAnchor h ε
  let d := (orderStart h ε - L).toNat
  let c := orderIntercept h ε L
  let t := orderClockTime ε r
  let z i := orderObs h ε (ξ i)
  let x (i : Fin m) := ξ i - h.sites.max' h.nonempty
  have hgap (w : Config ((packedSites p ε).card + d)) (i : Fin m) :
      orderScaled h ε r (particleHeight c w (z i)) ≤ b i ↔
        z i ≤ w.val ((j i).castAdd d) := by
    rw [← packed_particle_prefix_card_ge_iff]
    let right := (Finset.univ.filter (fun k => z i ≤ w.val k)).card
    let left := (Finset.univ.filter (fun k => w.val k < z i)).card
    have hc : (right : ℝ) + (left : ℝ) = ((packedSites p ε).card : ℝ) + d := by
      exact_mod_cast packed_particle_prefix_card_add_left w (z i)
    have hceil : (j i).val + 1 ≤ right ↔ observationLabel p ε r (x i) (b i) ≤ (right : ℤ) := by
      rw [← hj i]
      norm_cast
    change orderScaled h ε r (particleHeight c w (z i)) ≤ b i ↔ (j i).val + 1 ≤ right
    rw [hceil, observationLabel, Int.ceil_le]
    unfold orderScaled particleHeight orderCenter
    rw [mul_comm (Real.sqrt ε.val), ← le_div_iff₀ (Real.sqrt_pos_of_pos ε.property),
      div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
    have hz : z i = a + latticeObservation p ε (x i) := rfl
    have hci : c = packedHeightOffset p ε + a + orderLift h ε - 2 * (d : ℤ) := rfl
    rw [hz, hci]
    push_cast
    change (packedHeightOffset p ε : ℝ) + a + orderLift h ε - 2 * d -
      (a + latticeObservation p ε (x i)) + 2 * (left : ℝ) - orderLift h ε +
      r.val / (ε.val * Real.sqrt ε.val) ≤ b i / Real.sqrt ε.val ↔ _
    constructor <;> intro he <;> linarith only [hc, he]
  have hlim := heightClockLaw_box_limit (orderAligned h ε L) t c z
    (fun i => ⌊b i / Real.sqrt ε.val + orderLift h ε - orderCenter ε r⌋)
  simp_rw [← scaled_le_iff] at hlim
  change Tendsto (fun n => (orderBoxLaw ε r n).real (orderBoxEvent h ε r L ξ b)) atTop
    (𝓝 ((law t (orderAligned h ε L)).real
      {w | ∀ i, orderScaled h ε r (particleHeight c w (z i)) ≤ b i})) at hlim
  convert hlim using 2
  simp only [packedCdf, measureReal_def]
  congr 1
  simp_rw [hgap]
  rw [orderAligned, orderLaw_append_gap, orderLaw_shift]
  have hE : {w : Config (packedSites p ε).card | ∀ i, packedHeight p ε r w (x i) ≤ b i} =
      orderShiftConfig a ⁻¹' {w | ∀ i, z i ≤ w.val (j i)} := by
    ext w
    simp only [Set.mem_preimage, Set.mem_ofPred_eq]
    have hgap' (i : Fin m) : packedHeight p ε r w (x i) ≤ b i ↔
        latticeObservation p ε (x i) ≤ w.val (j i) :=
      packed_height_le_iff p ε r _ _ w _ (hj i)
    simp only [hgap', z, orderObs, orderShiftConfig, a, x, p, add_le_add_iff_left]
  rw [hE]
  rfl

private theorem clock_add (s : List ℤ) (f : ℤ → ℤ) (c : ℤ) :
    heightClockEvolve s (fun z => f z + c) = fun z => heightClockEvolve s f z + c := by
  induction s generalizing f with
  | nil => rfl
  | cons x s ih =>
    have he : heightClockStep (fun z => f z + c) x = fun z => heightClockStep f x z + c := by
      unfold heightClockStep
      have hh : (f (x - 1) + c = f x + c - 1 ∧ f (x + 1) + c = f x + c - 1) ↔
          (f (x - 1) = f x - 1 ∧ f (x + 1) = f x - 1) := by omega
      simp only [hh]
      split
      · funext z
        by_cases hz : z = x
        · simp [hz]; omega
        · simp [hz]
      · rfl
    simpa only [heightClockEvolve, List.foldl_cons, he] using ih (heightClockStep f x)

private theorem clock_step_slope (s : List ℤ) (f : ℤ → ℤ)
    (hf : ∀ z, |f (z + 1) - f z| = 1) (z : ℤ) :
    |heightClockEvolve s f (z + 1) - heightClockEvolve s f z| = 1 := by
  induction s generalizing f with
  | nil => exact hf z
  | cons x s ih => exact ih _ (heightClockStep_abs_sub _ _ hf)

private theorem obs_error (h : FiniteWedge) (ε : Positive) (L : ℤ)
    (hf : ∀ z, |orderBoxProfile h ε L (z + 1) - orderBoxProfile h ε L z| = 1)
    (s : List ℤ) (x : ℝ) :
    |heightClockEvolve s (orderBoxProfile h ε L) (orderObs h ε x) -
      heightClockEvolve s (orderBoxProfile h ε L) (orderLattice ε x)| ≤ 1 := by
  let a := orderLattice ε x
  let b := orderObs h ε x
  let F := heightClockEvolve s (orderBoxProfile h ε L)
  have hb : |b - a| ≤ 1 := orderPacked_observation_error h ε x
  have hb' := abs_le.mp hb
  have he : b = a - 1 ∨ b = a ∨ b = a + 1 := by omega
  change |F b - F a| ≤ 1
  rcases he with he | he | he
  · rw [he, abs_sub_comm]
    simpa only [sub_add_cancel] using (clock_step_slope s _ hf (a - 1)).le
  · simp [he]
  · rw [he]
    exact (clock_step_slope s _ hf a).le

private theorem boxProfile_slope (h : FiniteWedge) (ε : Positive) (L : ℤ)
    (hL : L ≤ orderStart h ε) (z : ℤ) :
    |orderBoxProfile h ε L (z + 1) - orderBoxProfile h ε L z| = 1 := by
  unfold orderBoxProfile
  rw [orderAligned_height _ _ _ hL, orderAligned_height _ _ _ hL]
  by_cases hz : L ≤ z
  · rw [max_eq_right hz, max_eq_right (show L ≤ z + 1 by omega)]
    simpa using orderPackedProfile_step h ε z
  · rw [max_eq_left (show z ≤ L by omega), max_eq_left (show z + 1 ≤ L by omega)]
    rw [show _ - _ = (-1 : ℤ) by omega, abs_neg, abs_one]

private theorem boxProfile_parity (h : FiniteWedge) (ε : Positive) (L : ℤ)
    (hL : L ≤ orderStart h ε) (z : ℤ) : orderBoxProfile h ε L z % 2 = z % 2 := by
  unfold orderBoxProfile
  rw [orderAligned_height _ _ _ hL]
  have hp := orderPackedProfile_parity h ε (max L z)
  omega

private theorem clock_le_add (s : List ℤ) (f g : ℤ → ℤ)
    (hf : ∀ z, |f (z + 1) - f z| = 1) (hg : ∀ z, |g (z + 1) - g z| = 1)
    (hp : ∀ z, f z % 2 = g z % 2) (hle : ∀ z, f z ≤ g z + 6) (z : ℤ) :
    heightClockEvolve s f z ≤ heightClockEvolve s g z + 6 := by
  have hstep (w : ℤ) : |(g (w + 1) + 6) - (g w + 6)| = 1 := by
    simpa only [add_sub_add_right_eq_sub] using hg w
  have hpar (w : ℤ) : f w % 2 = (g w + 6) % 2 := by have := hp w; omega
  simpa only [clock_add] using
    (heightClockEvolve_order_max s f (fun w => g w + 6) hf hstep hpar).1 hle z

private theorem max_slope (f g : ℤ → ℤ)
    (hf : ∀ z, |f (z + 1) - f z| = 1) (hg : ∀ z, |g (z + 1) - g z| = 1)
    (hp : ∀ z, f z % 2 = g z % 2) (z : ℤ) :
    |max (f (z + 1)) (g (z + 1)) - max (f z) (g z)| = 1 := by
  have hb := abs_max_sub_max_le_max (f (z + 1)) (g (z + 1)) (f z) (g z)
  rw [hf, hg, max_self] at hb
  have hpar (w : ℤ) : max (f w) (g w) % 2 = f w % 2 := by
    rcases le_total (f w) (g w) with h | h
    · rw [max_eq_right h, hp w]
    · rw [max_eq_left h]
  have he := abs_le.mp hb
  have hstep := (abs_eq (by decide : (0 : ℤ) ≤ 1)).mp (hf z)
  apply (abs_eq (by decide : (0 : ℤ) ≤ 1)).mpr
  have h₀ := hpar z
  have h₁ := hpar (z + 1)
  omega

private theorem scaled_add_error (f g : FiniteWedge) (ε r : Positive) (u v : ℤ)
    (huv : u ≤ v + 8) :
    orderScaled f ε r u ≤ orderScaled g ε r v + 9 * Real.sqrt ε.val := by
  have hf : 0 ≤ orderLift f ε := Int.emod_nonneg _ (by decide)
  have hg : orderLift g ε < 2 := Int.emod_lt_of_pos _ (by decide)
  have hu : u - orderLift f ε ≤ v - orderLift g ε + 9 := by omega
  have hreal : (u : ℝ) - orderLift f ε ≤ (v : ℝ) - orderLift g ε + 9 := by exact_mod_cast hu
  unfold orderScaled
  nlinarith only [mul_le_mul_of_nonneg_left hreal (Real.sqrt_nonneg ε.val)]

theorem orderBox_scaled_order (f g : FiniteWedge) (ε r : Positive) (L : ℤ)
    (hf : L ≤ orderStart f ε) (hg : L ≤ orderStart g ε)
    (hfg : ∀ x, wedgeValue f x ≤ wedgeValue g x) (s : List ℤ) (x : ℝ) :
    orderScaled f ε r (heightClockEvolve s (orderBoxProfile f ε L) (orderObs f ε x)) ≤
      orderScaled g ε r (heightClockEvolve s (orderBoxProfile g ε L) (orderObs g ε x)) +
        9 * Real.sqrt ε.val := by
  have ho (z : ℤ) : orderBoxProfile f ε L z ≤ orderBoxProfile g ε L z + 6 := by
    unfold orderBoxProfile
    rw [orderAligned_height _ _ _ hf, orderAligned_height _ _ _ hg]
    have := orderPackedProfile_le_add f g ε hfg (max L z)
    omega
  have hp (z : ℤ) := (boxProfile_parity f ε L hf z).trans (boxProfile_parity g ε L hg z).symm
  have he := clock_le_add s _ _ (boxProfile_slope f ε L hf) (boxProfile_slope g ε L hg)
    hp ho (orderLattice ε x)
  have h₁ := (abs_le.mp (obs_error f ε L (boxProfile_slope f ε L hf) s x)).2
  have h₂ := (abs_le.mp (obs_error g ε L (boxProfile_slope g ε L hg) s x)).1
  exact scaled_add_error f g ε r _ _ (by omega)

theorem orderBox_scaled_max (f g h : FiniteWedge) (ε r : Positive) (L : ℤ)
    (hf : L ≤ orderStart f ε) (hg : L ≤ orderStart g ε) (hhL : L ≤ orderStart h ε)
    (hh : ∀ x, wedgeValue h x = max (wedgeValue f x) (wedgeValue g x)) (s : List ℤ) (x : ℝ) :
    orderScaled h ε r (heightClockEvolve s (orderBoxProfile h ε L) (orderObs h ε x)) ≤
      max (orderScaled f ε r (heightClockEvolve s (orderBoxProfile f ε L) (orderObs f ε x)))
        (orderScaled g ε r (heightClockEvolve s (orderBoxProfile g ε L) (orderObs g ε x))) +
        9 * Real.sqrt ε.val := by
  let F := orderBoxProfile f ε L
  let G := orderBoxProfile g ε L
  let H := orderBoxProfile h ε L
  let M := fun z => max (F z) (G z)
  have hF := boxProfile_slope f ε L hf
  have hG := boxProfile_slope g ε L hg
  have hH := boxProfile_slope h ε L hhL
  have hp (z : ℤ) := (boxProfile_parity f ε L hf z).trans (boxProfile_parity g ε L hg z).symm
  have hm (z : ℤ) : H z ≤ M z + 6 := by
    dsimp only [H, M, F, G, orderBoxProfile]
    rw [orderAligned_height _ _ _ hhL, orderAligned_height _ _ _ hf, orderAligned_height _ _ _ hg,
      max_add_add_right]
    have := (abs_le.mp (orderPackedProfile_max_error f g h ε hh (max L z))).2
    omega
  have hpar (z : ℤ) : H z % 2 = M z % 2 := by
    change H z % 2 = max (F z) (G z) % 2
    rcases max_choice (F z) (G z) with he | he
    · rw [he]
      exact (boxProfile_parity h ε L hhL z).trans (boxProfile_parity f ε L hf z).symm
    · rw [he]
      exact (boxProfile_parity h ε L hhL z).trans (boxProfile_parity g ε L hg z).symm
  have he := clock_le_add s H M hH (max_slope F G hF hG hp) hpar hm (orderLattice ε x)
  change heightClockEvolve s H (orderLattice ε x) ≤ heightClockEvolve s M (orderLattice ε x) + 6 at he
  rw [(heightClockEvolve_order_max s F G hF hG hp).2] at he
  change heightClockEvolve s H (orderLattice ε x) ≤
    max (heightClockEvolve s F (orderLattice ε x)) (heightClockEvolve s G (orderLattice ε x)) + 6 at he
  have h₀ := (abs_le.mp (obs_error h ε L hH s x)).2
  rcases le_total (heightClockEvolve s F (orderLattice ε x))
      (heightClockEvolve s G (orderLattice ε x)) with hle | hge
  · rw [max_eq_right hle] at he
    have h₁ := (abs_le.mp (obs_error g ε L hG s x)).1
    exact (scaled_add_error h g ε r _ _ (by unfold H G at he; omega)).trans
      (add_le_add_left (le_max_right _ _) _)
  · rw [max_eq_left hge] at he
    have h₁ := (abs_le.mp (obs_error f ε L hF s x)).1
    exact (scaled_add_error h f ε r _ _ (by unfold H F at he; omega)).trans
      (add_le_add_left (le_max_left _ _) _)

end KPZDirectedLandscape.KPZFixedPoint
