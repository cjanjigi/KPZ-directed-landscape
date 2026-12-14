module

public import KPZDirectedLandscape.Brownian.Fdd.Increment
import all KPZDirectedLandscape.Brownian.Support.CenteredTube
import all KPZDirectedLandscape.Brownian.Support.Polygon
import KPZDirectedLandscape.Brownian.Fdd.Symmetry
import Mathlib.Topology.UniformSpace.HeineCantor

/-! Positive compact-window tube probabilities for pinned continuous templates.
The uniform approximation by mesh chords is used in the compact-barrier
argument at ls:471–473. -/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace KPZDirectedLandscape.Brownian

private theorem tube_chord_mesh_pos {V W : PathLaw} {m : ℝ}
    (hV : is_two_sided_wiener₂ V) (hW : is_two_sided_brownian 2 m W)
    (s : ℝ) (T : ℝ≥0) (hT : 0 < (T : ℝ))
    (g : C(ℝ, ℝ)) (hg : g 0 = 0) {ε : ℝ} (hε : 0 < ε) :
    0 < (W : Measure C(ℝ, ℝ))
      {f | ∀ t ∈ Icc (0 : ℝ) (T : ℝ), |f (s + t) - f s - g t| < ε} := by
  let a := ε / 4
  have ha : 0 < a := by dsimp [a]; positivity
  obtain ⟨δ, hδ, hmod⟩ :=
    Metric.uniformContinuousOn_iff.mp
      (isCompact_Icc.uniformContinuousOn_of_continuous g.continuous.continuousOn) a ha
  obtain ⟨N, hN⟩ := exists_nat_gt ((T : ℝ) / δ)
  have hn : (0 : ℝ) < N := (div_pos hT hδ).trans hN
  have hn1 : (1 : ℝ) ≤ N := by
    exact_mod_cast (show 1 ≤ N from Nat.one_le_iff_ne_zero.mpr (by exact_mod_cast hn.ne'))
  let D : ℝ≥0 := T / (N : ℝ≥0)
  have hDc : (D : ℝ) = (T : ℝ) / N := by simp [D]
  have hD : 0 < (D : ℝ) := hDc ▸ div_pos hT hn
  have hsmall : (D : ℝ) < δ := by
    rw [hDc, div_lt_iff₀ hn]
    rw [div_lt_iff₀ hδ] at hN
    simpa only [mul_comm] using hN
  have htotal : (N : ℝ) * (D : ℝ) = T := by rw [hDc, mul_div_cancel₀ _ hn.ne']
  let r := a / N
  have hr : 0 < r := div_pos ha hn
  let x (i : Fin N) := i.val * (D : ℝ)
  let c (i : Fin N) := (g (x i + D) - g (x i)) / (D : ℝ)
  let A (i : Fin N) := supportTube D (supportLine D (c i)) r
  have hp := brownian_support_mesh_pos hW s D N A
    (fun i => measurableSet_supportTube D (supportLine D (c i)) r)
    (fun i => brownian_affine_tube_pos hV hW _ D (c i) hr)
  refine hp.trans_le (measure_mono ?_)
  intro f hf t ht
  let F (u : ℝ) := f (s + u) - f s - g u
  have hlocal (i : Fin N) (u : ℝ) (hu : u ∈ Icc 0 (D : ℝ)) :
      |f (s + (x i + u)) - f (s + x i) - c i * u| < r := by
    have hh := hf i ⟨u, hu⟩
    change |f (s + x i + u) - f (s + x i) - c i * u| < r at hh
    simpa only [add_assoc] using hh
  have hsplit (i : Fin N) (u : ℝ) :
      F (x i + u) - F (x i) =
        (f (s + (x i + u)) - f (s + x i) - c i * u) +
          (c i * u - (g (x i + u) - g (x i))) := by
    dsimp [F]
    ring
  have hend (i : Fin N) : |F (x i + D) - F (x i)| ≤ r := by
    have he : c i * (D : ℝ) = g (x i + D) - g (x i) := div_mul_cancel₀ _ hD.ne'
    rw [hsplit, ← he, sub_self, add_zero]
    exact (hlocal i D ⟨D.coe_nonneg, le_rfl⟩).le
  have hcell (i : Fin N) (u : ℝ) (hu : u ∈ Icc 0 (D : ℝ)) :
      |F (x i + u) - F (x i)| < r + a := by
    have hiN : (i.val : ℝ) + 1 ≤ N := by exact_mod_cast i.isLt
    have hx : 0 ≤ x i := mul_nonneg (Nat.cast_nonneg _) D.coe_nonneg
    have hxD : x i + (D : ℝ) ≤ T := by
      rw [← htotal, show x i + (D : ℝ) = ((i.val : ℝ) + 1) * (D : ℝ) by dsimp [x]; ring]
      exact mul_le_mul_of_nonneg_right hiN D.coe_nonneg
    have hx0 : x i ∈ Icc (0 : ℝ) (T : ℝ) := ⟨hx, (le_add_of_nonneg_right D.coe_nonneg).trans hxD⟩
    have hx1 : x i + (D : ℝ) ∈ Icc (0 : ℝ) (T : ℝ) := ⟨add_nonneg hx D.coe_nonneg, hxD⟩
    have hxu : x i + u ∈ Icc (0 : ℝ) (T : ℝ) :=
      ⟨add_nonneg hx hu.1, (add_le_add_right hu.2 (x i)).trans hxD⟩
    have hleft := hmod (x i + u) hxu (x i) hx0 (by
      rw [Real.dist_eq, add_sub_cancel_left, abs_of_nonneg hu.1]
      exact hu.2.trans_lt hsmall)
    have hright := hmod (x i + u) hxu (x i + D) hx1 (by
      rw [Real.dist_eq, add_sub_add_left_eq_sub, abs_of_nonpos (sub_nonpos.mpr hu.2), neg_sub]
      exact (sub_le_self _ hu.1).trans_lt hsmall)
    rw [Real.dist_eq] at hleft hright
    rw [hsplit]
    exact (abs_add_le _ _).trans_lt
      (add_lt_add (hlocal i u hu) (brownian_support_chord_error g hD hu hleft hright))
  have h := brownian_support_mesh_error hr.le (add_pos hr ha) F (by simp [F, hg])
    hend hcell (show t ∈ Icc 0 ((N : ℝ) * (D : ℝ)) by rwa [htotal])
  have hsum : (N : ℝ) * r = a := mul_div_cancel₀ _ hn.ne'
  have hrle : r ≤ a := div_le_self ha.le hn1
  change |F t| < ε
  dsimp [a] at h hsum hrle
  linarith only [h, hsum, hrle, hε]

/-- Every pinned continuous template has positive strict tube probability on a compact forward window. -/
theorem measure_window_tube_pos {W : PathLaw} {m : ℝ}
    (hW : is_two_sided_brownian 2 m W) (s : ℝ) (T : ℝ≥0)
    (g : C(ℝ, ℝ)) (hg : g 0 = 0) {ε : ℝ} (hε : 0 < ε) :
    0 < (W : Measure C(ℝ, ℝ))
      {f | ∀ t ∈ Icc (0 : ℝ) (T : ℝ), |f (s + t) - f s - g t| < ε} := by
  rcases eq_or_lt_of_le T.coe_nonneg with hT | hT
  · have hset : {f : C(ℝ, ℝ) | ∀ t ∈ Icc (0 : ℝ) (T : ℝ),
        |f (s + t) - f s - g t| < ε} = univ := by
      ext f
      simp only [mem_ofPred_eq, mem_univ, iff_true]
      intro t ht
      have ht0 : t = 0 := le_antisymm (ht.2.trans_eq hT.symm) ht.1
      simpa only [ht0, hg, add_zero, sub_self, abs_zero] using hε
    rw [hset, measure_univ]
    exact zero_lt_one
  let V := W.map (addDrift (-m))
  have hV : is_two_sided_wiener₂ V := by
    simpa only [V, is_two_sided_wiener₂, add_neg_cancel] using
      is_two_sided_brownian_map_addDrift hW (-m)
  let g₀ := addDrift (-m) g
  have hg₀ : g₀ 0 = 0 := by
    change g 0 + -m * 0 = 0
    rw [hg, mul_zero, add_zero]
  let template : C(Icc (0 : ℝ) (T : ℝ), ℝ) := g₀.comp ⟨Subtype.val, continuous_subtype_val⟩
  let A := window s T ⁻¹' supportTube T template ε
  have hA : MeasurableSet A := (measurable_window s T) (measurableSet_supportTube T template ε)
  have hevent : A = {f | ∀ t ∈ Icc (0 : ℝ) (T : ℝ), |f (s + t) - f s - g₀ t| < ε} := by
    ext f
    change (∀ t : Icc (0 : ℝ) (T : ℝ), |f (s + t.val) - f s - g₀ t.val| < ε) ↔ _
    exact ⟨fun h t ht => h ⟨t, ht⟩, fun h t => h t t.property⟩
  have hp := tube_chord_mesh_pos hV hV s T hT g₀ hg₀ hε
  rw [← hevent, show (V : Measure C(ℝ, ℝ)) = (W : Measure C(ℝ, ℝ)).map (addDrift (-m))
    from ProbabilityMeasure.toMeasure_map W, Measure.map_apply (measurable_addDrift _) hA] at hp
  convert hp using 2
  rw [hevent]
  ext f
  change (∀ t ∈ Icc (0 : ℝ) (T : ℝ), |f (s + t) - f s - g t| < ε) ↔
    (∀ t ∈ Icc (0 : ℝ) (T : ℝ),
      |f (s + t) + -m * (s + t) - (f s + -m * s) - (g t + -m * t)| < ε)
  simp only [show ∀ t : ℝ,
      f (s + t) + -m * (s + t) - (f s + -m * s) - (g t + -m * t) =
        f (s + t) - f s - g t by intro t; ring]

end KPZDirectedLandscape.Brownian
