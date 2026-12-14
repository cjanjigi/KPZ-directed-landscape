module

import KPZDirectedLandscape.Brownian.Window.Coordinates
import KPZDirectedLandscape.Brownian.Window.Independence
import KPZDirectedLandscape.Brownian.Tail.Exponential
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.DenseEmbedding

/-! Compact-window tube events and positive small tubes for centered Brownian motion. -/

open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace
open scoped ENNReal NNReal Topology

namespace KPZDirectedLandscape.Brownian

/-- Strict uniform tube around a continuous template on a forward window. -/
private def supportTube (T : ℝ≥0) (g : C(Icc (0 : ℝ) (T : ℝ), ℝ)) (r : ℝ) :
    Set C(Icc (0 : ℝ) (T : ℝ), ℝ) :=
  {f | ∀ t, |f t - g t| < r}

private theorem measurableSet_supportTube (T : ℝ≥0) (g : C(Icc (0 : ℝ) (T : ℝ), ℝ)) (r : ℝ) :
    MeasurableSet (supportTube T g r) := by
  let I := Icc (0 : ℝ) (T : ℝ)
  let : Nonempty I := ⟨⟨0, le_rfl, T.coe_nonneg⟩⟩
  let e := denseSeq I
  let a (f : C(I, ℝ)) (n : ℕ) := |f (e n) - g (e n)|
  have hm : Measurable fun f => ⨆ n, a f n :=
    Measurable.iSup fun n => continuous_abs.measurable.comp
      ((ContinuousMap.measurable_eval (e n)).sub measurable_const)
  convert hm (measurableSet_Iio (a := r)) using 1
  ext f
  change (∀ t, |f t - g t| < r) ↔ (⨆ n, a f n) < r
  have hc : Continuous fun t => |f t - g t| := (f.continuous.sub g.continuous).abs
  obtain ⟨t, -, ht⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hc.continuousOn
  have hbound (n : ℕ) : a f n ≤ |f t - g t| := ht (mem_univ (e n))
  have hb : BddAbove (range (a f)) := ⟨_, by rintro _ ⟨n, rfl⟩; exact hbound n⟩
  refine ⟨fun h => (ciSup_le hbound).trans_lt (h t), fun h t' => ?_⟩
  have hle : |f t' - g t'| ≤ ⨆ n, a f n :=
    (denseRange_denseSeq I).induction_on
      (p := fun x => |f x - g x| ≤ ⨆ n, a f n) t'
      (isClosed_le hc continuous_const) (fun n => le_ciSup hb n)
  exact hle.trans_lt h

/-- Measurable positive events on successive equal-length windows have positive joint mass. -/
private theorem brownian_support_mesh_pos {W : PathLaw} {m : ℝ}
    (hW : is_two_sided_brownian 2 m W) (s : ℝ) (D : ℝ≥0) (N : ℕ)
    (A : Fin N → Set C(Icc (0 : ℝ) (D : ℝ), ℝ)) (hA : ∀ i, MeasurableSet (A i))
    (hpos : ∀ i, 0 < (W : Measure C(ℝ, ℝ)) (window (s + i.val * (D : ℝ)) D ⁻¹' A i)) :
    0 < (W : Measure C(ℝ, ℝ))
      {f | ∀ i : Fin N, window (s + i.val * (D : ℝ)) D f ∈ A i} := by
  let p (i : Fin N) := s + i.val * (D : ℝ)
  have hsep {i j : Fin N} (h : i < j) : p i + D ≤ p j := by
    have hij : (i.val : ℝ) + 1 ≤ j.val := by exact_mod_cast (show i.val + 1 ≤ j.val from h)
    calc
      p i + D = s + ((i.val : ℝ) + 1) * (D : ℝ) := by dsimp [p]; ring
      _ ≤ p j := add_le_add_right (mul_le_mul_of_nonneg_right hij D.coe_nonneg) s
  have hdisj : Pairwise fun i j => Disjoint (Ioo (p i) (p i + D)) (Ioo (p j) (p j + D)) := by
    intro i j hij
    rcases lt_or_gt_of_ne hij with h | h
    · exact Set.disjoint_left.mpr fun _ hi hj => (hi.2.trans_le (hsep h)).not_gt hj.1
    · exact Set.disjoint_left.mpr fun _ hi hj => (hj.2.trans_le (hsep h)).not_gt hi.1
  let μ := (W : Measure C(ℝ, ℝ))
  let X (f : C(ℝ, ℝ)) (i : Fin N) := window (p i) D f
  let ν (i : Fin N) := μ.map (window (p i) D)
  have hm (i : Fin N) : Measurable (window (p i) D) := measurable_window (p i) D
  have (i : Fin N) : IsProbabilityMeasure (ν i) :=
    (Measure.isProbabilityMeasure_map_iff (hm i).aemeasurable).2 inferInstance
  have hmap : μ.map X = Measure.pi ν :=
    (iIndepFun_windows hW N p (fun _ => D) hdisj).map_fun_eq_pi_map
      (fun i => (hm i).aemeasurable)
  have hrect : MeasurableSet (univ.pi A) := .univ_pi hA
  rw [show {f | ∀ i : Fin N, window (p i) D f ∈ A i} = X ⁻¹' univ.pi A by
    ext f
    simp [X]]
  change 0 < μ (X ⁻¹' univ.pi A)
  rw [← Measure.map_apply (Measurable.of_eval hm : Measurable X) hrect,
    hmap, Measure.pi_pi]
  exact pos_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun i _ =>
    (by rw [show ν i (A i) = μ (window (p i) D ⁻¹' A i) from Measure.map_apply (hm i) (hA i)]
        exact (hpos i).ne'))

/-- Accumulate endpoint errors along the mesh and add a single local oscillation error. -/
private theorem brownian_support_mesh_error {N : ℕ} {D r b : ℝ}
    (hr : 0 ≤ r) (hb : 0 < b) (F : ℝ → ℝ) (hF : F 0 = 0)
    (hend : ∀ i : Fin N, |F (i.val * D + D) - F (i.val * D)| ≤ r)
    (hcell : ∀ i : Fin N, ∀ u ∈ Icc 0 D, |F (i.val * D + u) - F (i.val * D)| < b)
    {t : ℝ} (ht : t ∈ Icc 0 ((N : ℝ) * D)) : |F t| < N * r + b := by
  have hend' (j : ℕ) (hj : j ≤ N) : |F (j * D)| ≤ j * r := by
    induction j with
    | zero => simp [hF]
    | succ j ih =>
        have h := hend ⟨j, hj⟩
        rw [Nat.cast_succ, add_mul, one_mul]
        calc
          |F ((j : ℝ) * D + D)| ≤
              |F (j * D + D) - F (j * D)| + |F (j * D)| := by
                simpa only [sub_add_cancel] using
                  abs_add_le (F (j * D + D) - F (j * D)) (F (j * D))
          _ ≤ r + j * r := add_le_add h (ih (Nat.le_of_succ_le hj))
          _ = ((j : ℝ) + 1) * r := by ring
  suffices hall : ∀ j : ℕ, j ≤ N → t ≤ j * D → |F t| < j * r + b from
    hall N le_rfl ht.2
  intro j hj hjt
  induction j with
  | zero =>
      have : t = 0 := le_antisymm (by simpa using hjt) ht.1
      simpa [this, hF] using hb
  | succ j ih =>
      have hjcast : (j : ℝ) ≤ (j.succ : ℝ) := by exact_mod_cast j.le_succ
      have hmono : (j : ℝ) * r + b ≤ (j.succ : ℝ) * r + b :=
        add_le_add_left (mul_le_mul_of_nonneg_right hjcast hr) b
      by_cases h : t ≤ j * D
      · exact (ih (Nat.le_of_succ_le hj) h).trans_le hmono
      have hu : t - (j : ℝ) * D ∈ Icc 0 D := by
        rw [Nat.cast_succ, add_mul, one_mul] at hjt
        exact ⟨sub_nonneg.mpr (le_of_not_ge h), sub_le_iff_le_add.mpr (by linarith only [hjt])⟩
      have hc := hcell ⟨j, hj⟩ _ hu
      rw [add_sub_cancel] at hc
      calc
        |F t| ≤ |F t - F (j * D)| + |F (j * D)| := by
          simpa only [sub_add_cancel] using abs_add_le (F t - F (j * D)) (F (j * D))
        _ < b + j * r := add_lt_add_of_lt_of_le hc (hend' j (Nat.le_of_succ_le hj))
        _ ≤ (j.succ : ℝ) * r + b := by rw [add_comm]; exact hmono

private theorem centered_box_lower {L a n : ℝ} (hL : 0 < L) (ha : 0 < a) (hn : 1 ≤ n) :
    ENNReal.ofReal (2 * a * gaussianPDFReal 0 (2 * Real.toNNReal L) a / n) ≤
      gaussianReal 0 (2 * Real.toNNReal (L / n)) (Icc (- (a / n)) (a / n)) := by
  have hn' : 0 < n := zero_lt_one.trans_le hn
  have hLn : 0 < L / n := div_pos hL hn'
  let v : ℝ≥0 := 2 * Real.toNNReal (L / n)
  let V : ℝ≥0 := 2 * Real.toNNReal L
  let S := Icc (-(a / n)) (a / n)
  have hv : (v : ℝ) = 2 * (L / n) := by simp [v, Real.toNNReal_of_nonneg hLn.le]
  have hV : (V : ℝ) = 2 * L := by simp [V, Real.toNNReal_of_nonneg hL.le]
  have hvpos : 0 < v := by exact_mod_cast (show 0 < (v : ℝ) by rw [hv]; positivity)
  have hnorm : (√(2 * Real.pi * (v : ℝ)))⁻¹ =
      √n * (√(2 * Real.pi * (V : ℝ)))⁻¹ := by
    rw [hv, hV, show 2 * Real.pi * (2 * (L / n)) = (2 * Real.pi * (2 * L)) / n by ring,
      Real.sqrt_div (by positivity), inv_div, div_eq_mul_inv]
  have hmono : ∀ x ∈ S, √n * gaussianPDFReal 0 V a ≤ gaussianPDFReal 0 v x := by
    intro x hx
    have hxn : x ^ 2 ≤ (a / n) ^ 2 := sq_le_sq.mpr
      (by rw [abs_of_pos (div_pos ha hn')]; exact abs_le.mpr hx)
    have hsq : x ^ 2 / (2 * (v : ℝ)) ≤ a ^ 2 / (2 * (V : ℝ)) := by
      rw [hv, hV]
      calc
        x ^ 2 / (2 * (2 * (L / n))) ≤ (a / n) ^ 2 / (2 * (2 * (L / n))) :=
          div_le_div_of_nonneg_right hxn (by positivity)
        _ = (a ^ 2 / (2 * (2 * L))) / n := by field_simp
        _ ≤ a ^ 2 / (2 * (2 * L)) := div_le_self (by positivity) hn
    rw [gaussianPDFReal_def, gaussianPDFReal_def, hnorm]
    simp only [sub_zero, neg_div, ← mul_assoc]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg hsq)) (by positivity)
  have hfinite : volume S ≠ ∞ := by simp [S, Real.volume_Icc]
  have hi := setIntegral_mono_on (μ := volume)
    (integrableOn_const hfinite : IntegrableOn (fun _ : ℝ => √n * gaussianPDFReal 0 V a) S)
    (integrable_gaussianPDFReal 0 v).integrableOn measurableSet_Icc hmono
  change _ ≤ gaussianReal 0 v S
  rw [gaussianReal_apply_eq_integral 0 hvpos.ne']
  apply ENNReal.ofReal_le_ofReal
  rw [setIntegral_const, Measure.real, show volume S = ENNReal.ofReal (a / n - -(a / n))
    from Real.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.mpr (neg_le_self (div_pos ha hn').le)), smul_eq_mul] at hi
  have hroot : 0 < √n := Real.sqrt_pos.mpr hn'
  have hsharp : 2 * a * gaussianPDFReal 0 V a / √n ≤ ∫ x in S, gaussianPDFReal 0 v x := by
    have hh : √n ^ 2 = n := Real.sq_sqrt hn'.le
    convert hi using 1
    field_simp
    rw [hh]
    ring
  have hroot_le : √n ≤ n := by
    have h1 : 1 ≤ √n := by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hn
    calc
      √n ≤ √n * √n := by simpa only [mul_one] using mul_le_mul_of_nonneg_left h1 hroot.le
      _ = n := Real.mul_self_sqrt hn'.le
  have hp := mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) ha.le)
    (gaussianPDFReal_nonneg 0 V a)
  exact (div_le_div_of_nonneg_left hp hroot hroot_le).trans hsharp

private theorem centered_mesh_tail {L a b : ℝ} (hL : 0 < L) (ha : 0 < a) (hb : 0 < b) :
    ∃ N : ℕ, 0 < N ∧
      4 * Real.exp (-(b ^ 2) / (4 * (L / N))) <
        2 * a * gaussianPDFReal 0 (2 * Real.toNNReal L) a / N := by
  let c := b ^ 2 / (4 * L)
  let p := 2 * a * gaussianPDFReal 0 (2 * Real.toNNReal L) a
  have hc : 0 < c := by dsimp [c]; positivity
  have hp : 0 < p := by
    refine mul_pos (by positivity) (gaussianPDFReal_pos _ _ _ ?_)
    positivity
  have hx : Tendsto (fun n : ℕ => c * (n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop hc
  have hlim := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp hx
  have hlim' : Tendsto (fun n : ℕ => 4 * ((n : ℝ) * Real.exp (-c * n))) atTop (𝓝 0) := by
    have hz := (tendsto_const_nhds (x := (4 : ℝ) / c)).mul hlim
    rw [mul_zero] at hz
    refine hz.congr fun n => ?_
    change (4 / c) * ((c * (n : ℝ)) ^ 1 * Real.exp (-(c * n))) = _
    rw [pow_one, neg_mul, ← mul_assoc, ← mul_assoc, div_mul_cancel₀ _ hc.ne', mul_assoc]
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hlim'.eventually (gt_mem_nhds hp))
  have h := hN (N + 1) (Nat.le_succ _)
  have hn : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
  refine ⟨N + 1, Nat.succ_pos _, (lt_div_iff₀ hn).2 ?_⟩
  change 4 * ((↑(N + 1) : ℝ) * Real.exp (-c * ↑(N + 1))) < p at h
  change 4 * Real.exp (-(b ^ 2) / (4 * (L / ↑(N + 1)))) * ↑(N + 1) < p
  convert h using 1
  rw [show -(b ^ 2) / (4 * (L / ↑(N + 1))) = -c * ↑(N + 1) by
    dsimp [c]; field_simp]
  ring

private theorem centered_cell_pos {W : PathLaw} (hW : is_two_sided_wiener₂ W)
    (s : ℝ) (D : ℝ≥0) (hD : 0 < D) (r b q : ℝ) (hq : 0 < q) (hb : 0 < b)
    (hbox : ENNReal.ofReal q ≤ gaussianReal 0 (2 * D) (Icc (-r) r))
    (htail : 4 * Real.exp (-(b ^ 2) / (4 * (D : ℝ))) < q) :
    0 < (W : Measure C(ℝ, ℝ)) (window s D ⁻¹'
      {f | f ⟨D, D.coe_nonneg, le_rfl⟩ ∈ Icc (-r) r ∧ f ∈ supportTube D 0 b}) := by
  let μ := (W : Measure C(ℝ, ℝ))
  let E := (fun f : C(ℝ, ℝ) => f (s + D) - f s) ⁻¹' Icc (-r) r
  let B : Set C(ℝ, ℝ) := {f | ∃ t ∈ Icc (0 : ℝ) (D : ℝ), b ≤ |f (s + t) - f s|}
  have hlaw := hasLaw_increment hW s (s + D)
  rw [add_sub_cancel_left, zero_mul, abs_of_nonneg D.coe_nonneg, Real.toNNReal_coe] at hlaw
  have he : ENNReal.ofReal q ≤ μ E := by
    let X (f : C(ℝ, ℝ)) := f (s + D) - f s
    have hX : Measurable X :=
      (ContinuousMap.measurable_eval (s + D)).sub (ContinuousMap.measurable_eval s)
    change _ ≤ μ (X ⁻¹' Icc (-r) r)
    rw [← Measure.map_apply hX measurableSet_Icc, hlaw.map_eq]
    exact hbox
  have ht := measure_abs_max_le hW s hD hb
  have hsmall : μ B < ENNReal.ofReal q :=
    (by simpa only [zero_mul, sub_zero, B, μ] using ht :
      μ B ≤ ENNReal.ofReal (4 * Real.exp (-(b ^ 2) / (4 * (D : ℝ))))).trans_lt
      ((ENNReal.ofReal_lt_ofReal_iff hq).2 htail)
  let A : Set C(Icc (0 : ℝ) (D : ℝ), ℝ) :=
    {f | f ⟨D, D.coe_nonneg, le_rfl⟩ ∈ Icc (-r) r ∧ f ∈ supportTube D 0 b}
  change 0 < μ (window s D ⁻¹' A)
  have hsub : E ⊆ (window s D ⁻¹' A) ∪ B := by
    intro f hf
    by_cases h : f ∈ B
    · exact Or.inr h
    · refine Or.inl ⟨hf, fun t => lt_of_not_ge ?_⟩
      intro ht
      exact h ⟨t, t.property, by
        change b ≤ |f (s + (t : ℝ)) - f s - 0| at ht
        simpa only [sub_zero] using ht⟩
  by_contra! h
  have hh := he.trans ((measure_mono hsub).trans (measure_union_le _ _))
  rw [nonpos_iff_eq_zero.mp h, zero_add] at hh
  exact hsmall.not_ge hh

/-- Centered Brownian motion has positive mass in every compact uniform tube about zero. -/
private theorem brownian_centered_tube_pos {W : PathLaw} (hW : is_two_sided_wiener₂ W)
    (s : ℝ) (T : ℝ≥0) {ε : ℝ} (hε : 0 < ε) :
    0 < (W : Measure C(ℝ, ℝ)) (window s T ⁻¹' supportTube T 0 ε) := by
  rcases eq_or_lt_of_le T.coe_nonneg with hT | hT
  · have hset : window s T ⁻¹' supportTube T 0 ε = univ := by
      ext f
      simp only [mem_preimage, supportTube, mem_ofPred_eq, mem_univ, iff_true]
      intro t
      have ht : (t : ℝ) = 0 := le_antisymm (t.property.2.trans_eq hT.symm) t.property.1
      change |f (s + t.val) - f s - 0| < ε
      simpa only [ht, add_zero, sub_self, sub_zero, abs_zero] using hε
    simp [hset]
  let a := ε / 2
  have ha : 0 < a := by dsimp [a]; positivity
  obtain ⟨N, hN, htail⟩ := centered_mesh_tail hT ha ha
  have hn : (0 : ℝ) < N := by exact_mod_cast hN
  have hn1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  let D : ℝ≥0 := T / (N : ℝ≥0)
  have hD : 0 < D := by
    have : 0 < T := by exact_mod_cast hT
    exact div_pos this (by exact_mod_cast hN)
  have hDc : (D : ℝ) = (T : ℝ) / N := by simp [D]
  have hDr : Real.toNNReal ((T : ℝ) / N) = D := by rw [← hDc, Real.toNNReal_coe]
  let r := a / N
  let q := 2 * a * gaussianPDFReal 0 (2 * T) a / N
  have hq : 0 < q := by
    have hV : (2 * T : ℝ≥0) ≠ 0 := mul_ne_zero (by norm_num) (by exact_mod_cast hT.ne')
    dsimp [q]
    exact div_pos (mul_pos (by positivity) (gaussianPDFReal_pos _ _ _ hV)) hn
  let A : Set C(Icc (0 : ℝ) (D : ℝ), ℝ) :=
    {f | f ⟨D, D.coe_nonneg, le_rfl⟩ ∈ Icc (-r) r ∧ f ∈ supportTube D 0 a}
  have hA : MeasurableSet A :=
    ((ContinuousMap.measurable_eval _) measurableSet_Icc).inter (measurableSet_supportTube D 0 a)
  have hbox := centered_box_lower hT ha hn1
  rw [hDr, Real.toNNReal_coe] at hbox
  rw [← hDc, Real.toNNReal_coe] at htail
  have hpos := brownian_support_mesh_pos hW s D N (fun _ => A) (fun _ => hA)
    (fun i => centered_cell_pos hW _ D hD r a q hq ha hbox htail)
  refine hpos.trans_le (measure_mono ?_)
  intro f hf
  let F (t : ℝ) := f (s + t) - f s
  intro t
  have ht : (t : ℝ) ∈ Icc 0 ((N : ℝ) * (D : ℝ)) := by
    rw [hDc, mul_div_cancel₀ _ hn.ne']
    exact t.property
  have he := brownian_support_mesh_error (div_nonneg ha.le hn.le) ha F
    (by simp [F]) (N := N) (r := r)
    (fun i => by
      have hi := (hf i).1
      change f ((s + i.val * (D : ℝ)) + D) - f (s + i.val * (D : ℝ)) ∈ Icc (-r) r at hi
      simpa only [F, sub_sub_sub_cancel_right, add_assoc] using abs_le.mpr hi)
    (fun i u hu => by
      have hi := (hf i).2 ⟨u, hu⟩
      change |f ((s + i.val * (D : ℝ)) + u) - f (s + i.val * (D : ℝ)) - 0| < a at hi
      simpa only [F, sub_sub_sub_cancel_right, add_assoc, sub_zero] using hi) ht
  change |F t - 0| < ε
  rw [sub_zero]
  rwa [show (N : ℝ) * r + a = ε by dsimp [r, a]; field_simp; ring] at he

end KPZDirectedLandscape.Brownian
