module

public import KPZDirectedLandscape.KPZFixedPoint.Order.GlobalRounding
import KPZDirectedLandscape.TASEP.Pack.LatticeHeight2

/-! Order and max for global cones, and comparison with the packed envelope. -/

@[expose] public section

namespace KPZDirectedLandscape.KPZFixedPoint

open TASEP

/-- The envelope of the globally rounded peaks, allowing coincident lattice sites. -/
noncomputable def orderGlobalProfile (h : FiniteWedge) (ε : Positive) (z : ℤ) : ℤ :=
  h.sites.attach.sup' (by simpa using h.nonempty)
    (fun x => orderGlobalHeight ε x (h.height x) - |z - orderLattice ε x|)

/-- The packed envelope expressed in global lattice coordinates and parity. -/
noncomputable def orderPackedProfile (h : FiniteWedge) (ε : Positive) (z : ℤ) : ℤ :=
  packedInitialHeight (packedWedge h) ε (z - orderAnchor h ε) + orderLift h ε

private theorem global_cone_le (h : FiniteWedge) (ε : Positive) (z : ℤ) (x : h.sites) :
    orderGlobalHeight ε x (h.height x) - |z - orderLattice ε x| ≤
      orderGlobalProfile h ε z :=
  Finset.le_sup' (fun y : h.sites => orderGlobalHeight ε y (h.height y) - |z - orderLattice ε y|)
    (Finset.mem_attach _ x)

private theorem global_cone_attains (h : FiniteWedge) (ε : Positive) (z : ℤ) :
    ∃ x : h.sites, orderGlobalProfile h ε z =
      orderGlobalHeight ε x (h.height x) - |z - orderLattice ε x| := by
  obtain ⟨x, _, hx⟩ := Finset.exists_mem_eq_sup'
    (s := h.sites.attach) (by simpa using h.nonempty)
    (fun x => orderGlobalHeight ε x (h.height x) - |z - orderLattice ε x|)
  exact ⟨x, hx⟩

private theorem site_of_wedgeValue_le {f g : FiniteWedge} (x : f.sites)
    (hfg : wedgeValue f x ≤ wedgeValue g x) :
    ∃ hx : (x : ℝ) ∈ g.sites, f.height x ≤ g.height ⟨x, hx⟩ := by
  classical
  by_cases hx : (x : ℝ) ∈ g.sites
  · exact ⟨hx, by simpa [wedgeValue, x.property, hx] using hfg⟩
  · simp [wedgeValue, x.property, hx] at hfg

private theorem global_order (f g : FiniteWedge) (ε : Positive)
    (hfg : ∀ x, wedgeValue f x ≤ wedgeValue g x) (z : ℤ) :
    orderGlobalProfile f ε z ≤ orderGlobalProfile g ε z := by
  obtain ⟨x, hx⟩ := global_cone_attains f ε z
  obtain ⟨hm, hh⟩ := site_of_wedgeValue_le x (hfg x)
  rw [hx]
  exact (sub_le_sub_right (orderGlobalHeight_mono ε x hh) _).trans
    (global_cone_le g ε z ⟨x, hm⟩)

private theorem global_max (f g h : FiniteWedge) (ε : Positive)
    (hh : ∀ x, wedgeValue h x = max (wedgeValue f x) (wedgeValue g x)) (z : ℤ) :
    orderGlobalProfile h ε z = max (orderGlobalProfile f ε z) (orderGlobalProfile g ε z) := by
  apply le_antisymm _ (max_le
    (global_order f h ε (fun x => (le_max_left _ _).trans_eq (hh x).symm) z)
    (global_order g h ε (fun x => (le_max_right _ _).trans_eq (hh x).symm) z))
  obtain ⟨x, hx⟩ := global_cone_attains h ε z
  have hc {v : FiniteWedge} (he : wedgeValue h x = wedgeValue v x) :
      orderGlobalProfile h ε z ≤ orderGlobalProfile v ε z := by
    obtain ⟨hm, hle⟩ := site_of_wedgeValue_le x he.le
    rw [hx]
    exact (sub_le_sub_right (orderGlobalHeight_mono ε x hle) _).trans
      (global_cone_le v ε z ⟨x, hm⟩)
  rcases le_total (wedgeValue f x) (wedgeValue g x) with hfg | hgf
  · exact (hc ((hh x).trans (max_eq_right hfg))).trans (le_max_right _ _)
  · exact (hc ((hh x).trans (max_eq_left hgf))).trans (le_max_left _ _)

private theorem packed_global_error (h : FiniteWedge) (ε : Positive) (z : ℤ) :
    |orderPackedProfile h ε z - orderGlobalProfile h ε z| ≤ 3 := by
  obtain ⟨j, hj⟩ := packedInitialHeight_exists_cone (packedWedge h) ε (z - orderAnchor h ε)
  have he₁ := (abs_le.mp (orderPacked_cone_error h ε j z)).2
  have he₂ := global_cone_le h ε z (orderPackedSite h j)
  obtain ⟨x, hx⟩ := global_cone_attains h ε z
  let i := (orderPackedSite h).symm x
  have hi : orderPackedSite h i = x := Equiv.apply_symm_apply _ _
  have he₃ := (abs_le.mp (orderPacked_cone_error h ε i z)).1
  rw [hi] at he₃
  have he₄ := packed_cone_le_initialHeight (packedWedge h) ε (z - orderAnchor h ε) i
  unfold orderPackedProfile
  exact abs_le.mpr ⟨by omega, by omega⟩

theorem orderPackedProfile_le_add (f g : FiniteWedge) (ε : Positive)
    (hfg : ∀ x, wedgeValue f x ≤ wedgeValue g x) (z : ℤ) :
    orderPackedProfile f ε z ≤ orderPackedProfile g ε z + 6 := by
  have hf := (abs_le.mp (packed_global_error f ε z)).2
  have hg := (abs_le.mp (packed_global_error g ε z)).1
  have hfg' := global_order f g ε hfg z
  omega

theorem orderPackedProfile_max_error (f g h : FiniteWedge) (ε : Positive)
    (hh : ∀ x, wedgeValue h x = max (wedgeValue f x) (wedgeValue g x)) (z : ℤ) :
    |orderPackedProfile h ε z - max (orderPackedProfile f ε z) (orderPackedProfile g ε z)| ≤ 6 := by
  have hf := packed_global_error f ε z
  have hg := packed_global_error g ε z
  have hp := packed_global_error h ε z
  rw [global_max f g h ε hh] at hp
  have hm := (abs_max_sub_max_le_max (orderPackedProfile f ε z) (orderPackedProfile g ε z)
    (orderGlobalProfile f ε z) (orderGlobalProfile g ε z)).trans (max_le hf hg)
  have ht := abs_sub_le (orderPackedProfile h ε z)
    (max (orderGlobalProfile f ε z) (orderGlobalProfile g ε z))
    (max (orderPackedProfile f ε z) (orderPackedProfile g ε z))
  rw [abs_sub_comm (max (orderGlobalProfile f ε z) (orderGlobalProfile g ε z))] at ht
  exact ht.trans (by omega)

theorem orderPackedProfile_parity (h : FiniteWedge) (ε : Positive) (z : ℤ) :
    orderPackedProfile h ε z % 2 = z % 2 := by
  have hp := packedInitialHeight_mod_two (packedWedge h) ε (z - orderAnchor h ε)
  unfold orderPackedProfile orderLift
  omega

theorem orderPackedProfile_step (h : FiniteWedge) (ε : Positive) (z : ℤ) :
    |orderPackedProfile h ε (z + 1) - orderPackedProfile h ε z| = 1 := by
  have hs := packedInitialHeight_step (packedWedge h) ε (z - orderAnchor h ε)
  unfold orderPackedProfile
  rw [show z + 1 - orderAnchor h ε = z - orderAnchor h ε + 1 by omega]
  rcases hs with hs | hs
  · rw [show _ - _ = (1 : ℤ) by omega, abs_one]
  · rw [show _ - _ = (-1 : ℤ) by omega, abs_neg, abs_one]

end KPZDirectedLandscape.KPZFixedPoint
