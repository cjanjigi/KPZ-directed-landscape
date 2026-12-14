module

public import KPZDirectedLandscape.KPZFixedPoint.Recenter.WedgeCoordinates
public import KPZDirectedLandscape.TASEP.Height.Defs
import KPZDirectedLandscape.TASEP.Pack.Wedge2
import Mathlib.Algebra.Order.Floor.Ring

/-! Common spatial floors, parity lifts, and the error on each cone. -/

@[expose] public section

namespace KPZDirectedLandscape.KPZFixedPoint

open TASEP

noncomputable def wedgeValue (h : FiniteWedge) (x : ℝ) : EReal := by
  classical
  exact if hx : x ∈ h.sites then (h.height ⟨x, hx⟩ : EReal) else ⊥

/-- Global lattice location at the spatial mesh of MQR (3.1). -/
noncomputable def orderLattice (ε : Positive) (x : ℝ) : ℤ := ⌊2 * x / ε.val⌋

/-- The spatial frame of the rightmost peak. -/
noncomputable def orderAnchor (h : FiniteWedge) (ε : Positive) : ℤ :=
  orderLattice ε (h.sites.max' h.nonempty)

/-- The lift puts every translated profile in the parity class of its argument. -/
noncomputable def orderLift (h : FiniteWedge) (ε : Positive) : ℤ :=
  orderAnchor h ε % 2

/-- Enumerate the finite support from the right. -/
noncomputable def orderPackedSite (h : FiniteWedge) :
    Fin (h.sites.card - 1 + 1) ≃ h.sites :=
  (Equiv.ofBijective Fin.rev Fin.rev_bijective).trans
    (h.sites.orderIsoOfFin (Nat.sub_add_cancel (Finset.card_pos.mpr h.nonempty)).symm).toEquiv

theorem orderPacked_time (h : FiniteWedge) (i : Fin (h.sites.card - 1 + 1)) :
    (packedWedge h).time i = h.sites.max' h.nonempty - (orderPackedSite h i : ℝ) := rfl

theorem orderPacked_height (h : FiniteWedge) (i : Fin (h.sites.card - 1 + 1)) :
    (packedWedge h).height i = h.height (orderPackedSite h i) := rfl

theorem orderPacked_time_zero (h : FiniteWedge) : (packedWedge h).time 0 = 0 := by
  rw [orderPacked_time, sub_eq_zero]
  let hc : h.sites.card = h.sites.card - 1 + 1 :=
    (Nat.sub_add_cancel (Finset.card_pos.mpr h.nonempty)).symm
  change h.sites.max' h.nonempty = h.sites.orderEmbOfFin hc (0 : Fin _).rev
  symm
  rw [show (0 : Fin (h.sites.card - 1 + 1)).rev =
    ⟨h.sites.card - 1 + 1 - 1, Nat.sub_lt (Nat.succ_pos _) (Nat.succ_pos 0)⟩ by
      apply Fin.ext
      simp [Fin.rev]]
  exact Finset.orderEmbOfFin_last hc (Nat.succ_pos _)

private theorem floor_frame (ε : Positive) (x a : ℝ) :
    |orderLattice ε a + ⌊2 * (x - a) / ε.val⌋ - orderLattice ε x| ≤ 1 := by
  have he : 2 * a / ε.val + 2 * (x - a) / ε.val = 2 * x / ε.val := by ring
  have h₁ := Int.floor_le (2 * a / ε.val)
  have h₂ := Int.lt_floor_add_one (2 * a / ε.val)
  have h₃ := Int.floor_le (2 * (x - a) / ε.val)
  have h₄ := Int.lt_floor_add_one (2 * (x - a) / ε.val)
  have h₅ := Int.floor_le (2 * x / ε.val)
  have h₆ := Int.lt_floor_add_one (2 * x / ε.val)
  unfold orderLattice
  apply abs_le.mpr
  have hlo : (⌊2 * x / ε.val⌋ : ℝ) <
      (⌊2 * a / ε.val⌋ : ℝ) + ⌊2 * (x - a) / ε.val⌋ + 2 := by linarith
  have hhi : (⌊2 * a / ε.val⌋ : ℝ) + ⌊2 * (x - a) / ε.val⌋ <
      (⌊2 * x / ε.val⌋ : ℝ) + 1 := by linarith
  have hlo' : ⌊2 * x / ε.val⌋ < ⌊2 * a / ε.val⌋ + ⌊2 * (x - a) / ε.val⌋ + 2 := by
    exact_mod_cast hlo
  have hhi' : ⌊2 * a / ε.val⌋ + ⌊2 * (x - a) / ε.val⌋ < ⌊2 * x / ε.val⌋ + 1 := by
    exact_mod_cast hhi
  omega

theorem orderPacked_observation_error (h : FiniteWedge) (ε : Positive) (x : ℝ) :
    |orderAnchor h ε + latticeObservation (packedWedge h) ε
      (x - h.sites.max' h.nonempty) - orderLattice ε x| ≤ 1 := by
  simpa [orderAnchor, latticeObservation, orderPacked_time_zero] using
    floor_frame ε x (h.sites.max' h.nonempty)

theorem orderPacked_peak_error (h : FiniteWedge) (ε : Positive)
    (i : Fin (h.sites.card - 1 + 1)) :
    |orderAnchor h ε + latticePeak (packedWedge h) ε i -
      orderLattice ε (orderPackedSite h i)| ≤ 1 := by
  rw [latticePeak, orderPacked_time_zero, orderPacked_time, zero_sub, neg_sub]
  exact floor_frame ε _ _

/-- Parity rounding at the global site is monotone in the real height. -/
noncomputable def orderGlobalHeight (ε : Positive) (x a : ℝ) : ℤ :=
  let z := orderLattice ε x
  2 * ⌊(a / Real.sqrt ε.val - z) / 2⌋ + z

theorem orderGlobalHeight_mono (ε : Positive) (x : ℝ) :
    Monotone (orderGlobalHeight ε x) := by
  intro a b hab
  simp only [orderGlobalHeight]
  have h := Int.floor_mono (show (a / Real.sqrt ε.val - (orderLattice ε x : ℝ)) / 2 ≤
      (b / Real.sqrt ε.val - (orderLattice ε x : ℝ)) / 2 by
    gcongr)
  omega

private theorem orderGlobalHeight_bounds (ε : Positive) (x a : ℝ) :
    (orderGlobalHeight ε x a : ℝ) ≤ a / Real.sqrt ε.val ∧
    a / Real.sqrt ε.val < (orderGlobalHeight ε x a : ℝ) + 2 := by
  unfold orderGlobalHeight
  push_cast
  constructor
  · linarith only [Int.floor_le ((a / Real.sqrt ε.val - (orderLattice ε x : ℝ)) / 2)]
  · linarith only [Int.lt_floor_add_one ((a / Real.sqrt ε.val - (orderLattice ε x : ℝ)) / 2)]

/-- A cone from the packed frame differs from its global rounding by at most three units. -/
theorem orderPacked_cone_error (h : FiniteWedge) (ε : Positive)
    (i : Fin (h.sites.card - 1 + 1)) (z : ℤ) :
    |(latticePeakHeight (packedWedge h) ε i -
      |z - orderAnchor h ε - latticePeak (packedWedge h) ε i| + orderLift h ε) -
      (orderGlobalHeight ε (orderPackedSite h i) (h.height (orderPackedSite h i)) -
        |z - orderLattice ε (orderPackedSite h i)|)| ≤ 3 := by
  let x := orderPackedSite h i
  let p := latticePeak (packedWedge h) ε i
  let q := orderLattice ε x
  let a := orderAnchor h ε
  let H := latticePeakHeight (packedWedge h) ε i
  let G := orderGlobalHeight ε x (h.height x)
  change |(H - |z - a - p| + a % 2) - (G - |z - q|)| ≤ 3
  have hpos : |a + p - q| ≤ 1 := orderPacked_peak_error h ε i
  have hH := latticePeakHeight_bounds (packedWedge h) ε i
  rw [orderPacked_height] at hH
  have hG := orderGlobalHeight_bounds ε x (h.height x)
  have hHG : -(2 : ℝ) < (H : ℝ) - G ∧ (H : ℝ) - G < 2 := by
    change (H : ℝ) ≤ h.height x / Real.sqrt ε.val ∧
      h.height x / Real.sqrt ε.val < (H : ℝ) + 2 at hH
    change (G : ℝ) ≤ h.height x / Real.sqrt ε.val ∧
      h.height x / Real.sqrt ε.val < (G : ℝ) + 2 at hG
    constructor <;> linarith only [hH.1, hH.2, hG.1, hG.2]
  have hlat : -2 < H - G ∧ H - G < 2 := by exact_mod_cast hHG
  have hd := abs_abs_sub_abs_le_abs_sub (z - a - p) (z - q)
  rw [show z - a - p - (z - q) = -(a + p - q) by omega, abs_neg] at hd
  have hdist := abs_le.mp (hd.trans hpos)
  exact abs_le.mpr ⟨by omega, by omega⟩

end KPZDirectedLandscape.KPZFixedPoint
