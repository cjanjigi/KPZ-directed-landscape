module

public import KPZDirectedLandscape.KPZFixedPoint.UpperKernel.GridMax
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.Order.Floor.Semiring

/-! First-hit estimates on integer time intervals, with a summable cubic envelope. -/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators Classical ENNReal NNReal Topology

namespace KPZDirectedLandscape.KPZFixedPoint

private theorem upperKernel_hit_unique {h : FiniteWedge} {left : Bool} {z : ℝ}
    {w : h.sites → ℝ} {i j : h.sites} (hi : mqrHitAt h left i z w)
    (hj : mqrHitAt h left j z w) : i = j := by
  rcases lt_trichotomy (sideDistance left i) (sideDistance left j) with hlt | he | hgt
  · exact ((not_lt_of_ge hi.2.1) (hj.2.2 i hi.1 hlt)).elim
  · apply Subtype.ext
    cases left
    · exact he
    · exact neg_injective he
  · exact ((not_lt_of_ge hj.2.1) (hi.2.2 j hj.1 hgt)).elim

private noncomputable def upperKernel_intervalExponent (L : ℝ) (n : ℕ) : ℝ :=
  -(2 * (n : ℝ) ^ 3 / 3) + L * ((n : ℝ) + 1) ^ 2 + 3 * L * ((n : ℝ) + 1)

private noncomputable def upperKernel_intervalMass (L : ℝ) (n : ℕ) : ℝ :=
  3 * Real.exp (upperKernel_intervalExponent L n + 16 * ((n : ℝ) + 1))

private theorem upperKernel_intervalMass_summable {L : ℝ} (hL : 0 ≤ L) :
    Summable (upperKernel_intervalMass L) := by
  apply (Real.summable_exp_neg_nat.mul_left 3).of_norm_bounded_eventually_nat
  obtain ⟨N, hN⟩ := exists_nat_ge (3 * (10 * L + 33))
  refine eventually_atTop.2 ⟨max 1 N, fun n hn => ?_⟩
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (le_max_left 1 N).trans hn
  have hnN : (N : ℝ) ≤ n := by exact_mod_cast (le_max_right 1 N).trans hn
  have hn0 : (0 : ℝ) ≤ n := by positivity
  have hlin : (n : ℝ) + 1 ≤ 2 * n := by linarith
  have hsq : ((n : ℝ) + 1) ^ 2 ≤ 4 * (n : ℝ) ^ 2 := by
    calc
      _ ≤ (2 * (n : ℝ)) ^ 2 := pow_le_pow_left₀ (by positivity) hlin 2
      _ = _ := by ring
  have hlinear : (n : ℝ) + 1 ≤ 2 * (n : ℝ) ^ 2 := by nlinarith [mul_nonneg hn0 (sub_nonneg.mpr hn1)]
  have hc := mul_le_mul_of_nonneg_right (hN.trans hnN) (sq_nonneg (n : ℝ))
  have hq : upperKernel_intervalExponent L n + 16 * ((n : ℝ) + 1) ≤ -(n : ℝ) := by
    unfold upperKernel_intervalExponent
    nlinarith only [hc, mul_le_mul_of_nonneg_left hsq hL,
      mul_le_mul_of_nonneg_left hlinear (show 0 ≤ 3 * L by positivity),
      hlinear, mul_nonneg hn0 (sub_nonneg.mpr hn1), mul_nonneg (sq_nonneg (n : ℝ)) hL]
  rw [Real.norm_of_nonneg (by unfold upperKernel_intervalMass; positivity)]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hq) (by norm_num)

private theorem upperKernel_hit_integrand_tilt
    (h_airyKernel_unit_neg_eq : ∀ τ Z u : ℝ,
      airyKernel ⟨1, zero_lt_one⟩ (-τ) Z u =
        Real.exp (-(2 * τ ^ 3 / 3) + τ * (Z - u)) *
          airyKernel ⟨1, zero_lt_one⟩ 0 0 (u - Z + τ ^ 2))
    {A : ℝ} (hA : 0 ≤ A)
    (hfree : ∀ z v : ℝ, ‖airyKernel ⟨1, zero_lt_one⟩ 0 z v‖ ≤ A * Real.exp (z - v))
    {L : ℝ} (hL : 0 ≤ L) (h : FiniteWedge)
    (hbar : ∀ y : h.sites, h.height y ≤ L * |y.val|)
    {left : Bool} {u z b : ℝ} (hu : 0 ≤ u) (hb₁ : -2 ≤ b) (hb₂ : b ≤ 1)
    {i : h.sites} {w : h.sites → ℝ} (hhit : mqrHitAt h left i z w)
    {n : ℕ} (hn : (n : ℝ) ≤ sideDistance left i)
    (hτn : sideDistance left i ≤ (n : ℝ) + 1)
    {M : ℝ} (hM : |gridBrownian h.sites w i| ≤ M) :
    ‖hittingAiryIntegrand h left ⟨1, zero_lt_one⟩ 0 z u i w‖ ≤
      (A * Real.exp (-u) * Real.exp (b * z)) *
        (Real.exp (upperKernel_intervalExponent L n) * Real.exp (2 * M)) := by
  let τ := sideDistance left i
  let W := gridBrownian h.sites w i
  let Z := z + W
  have hτ : 0 ≤ τ := hhit.1
  have hZ : Z ≤ L * τ := hhit.2.1.trans (by
    change h.height i ≤ L * sideDistance left i
    rw [upperKernel_distance_eq_abs left _ hτ]
    exact hbar i)
  have hcubic : (n : ℝ) ^ 3 ≤ τ ^ 3 := pow_le_pow_left₀ (by positivity) hn 3
  have hquad : τ ^ 2 ≤ ((n : ℝ) + 1) ^ 2 := pow_le_pow_left₀ hτ hτn 2
  have hbarT := mul_le_mul_of_nonneg_left hτn hL
  have hWt : b * W ≤ 2 * M := by
    have hab : |b| ≤ 2 := abs_le.mpr ⟨by linarith, by linarith⟩
    calc
      b * W ≤ |b * W| := le_abs_self _
      _ = |b| * |W| := abs_mul _ _
      _ ≤ 2 * M := mul_le_mul hab hM (abs_nonneg _) (by norm_num)
  have hlin : (1 - b) * Z ≤ 3 * L * ((n : ℝ) + 1) := by
    calc
      _ ≤ (1 - b) * (L * ((n : ℝ) + 1)) :=
        mul_le_mul_of_nonneg_left (hZ.trans hbarT) (sub_nonneg.mpr hb₂)
      _ ≤ 3 * (L * ((n : ℝ) + 1)) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = _ := by ring
  have hpow : -(2 * τ ^ 3 / 3) + τ * (Z - u) - (u - Z + τ ^ 2) ≤
      -u + b * z + upperKernel_intervalExponent L n + 2 * M := by
    unfold upperKernel_intervalExponent
    have hsplit : Z = b * z + b * W + (1 - b) * Z := by dsimp [Z]; ring
    nlinarith only [hcubic, mul_le_mul_of_nonneg_left hquad hL,
      mul_le_mul_of_nonneg_left hZ hτ, mul_nonneg hτ hu, sq_nonneg τ, hWt, hlin, hsplit]
  rw [mqrHittingAiryIntegrand_if, ite_eq_left hhit, zero_sub, h_airyKernel_unit_neg_eq,
    norm_mul, Real.norm_of_nonneg (Real.exp_nonneg _)]
  refine (mul_le_mul_of_nonneg_left (hfree 0 (u - Z + τ ^ 2)) (Real.exp_nonneg _)).trans ?_
  rw [zero_sub, ← mul_left_comm, ← Real.exp_add]
  calc
    _ ≤ A * Real.exp (-u + b * z + upperKernel_intervalExponent L n + 2 * M) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hpow) hA
    _ = _ := by simp only [Real.exp_add]; ring

/-- All three height estimates follow from tilts in the interval `[-2, 1]`. -/
theorem norm_upperKernel_hit_tilts
    (h_airyKernel_unit_neg_eq : ∀ τ Z u : ℝ,
      airyKernel ⟨1, zero_lt_one⟩ (-τ) Z u =
        Real.exp (-(2 * τ ^ 3 / 3) + τ * (Z - u)) *
          airyKernel ⟨1, zero_lt_one⟩ 0 0 (u - Z + τ ^ 2))
    (h_norm_airyKernel_unit_zero_le : ∃ C : ℝ, 0 ≤ C ∧ ∀ z v : ℝ,
      ‖airyKernel ⟨1, zero_lt_one⟩ 0 z v‖ ≤ C * Real.exp (z - v))
    (L : ℝ) (hL : 0 ≤ L) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (h : FiniteWedge),
      (∀ y : h.sites, h.height y ≤ L * |y.val|) →
      ∀ (left : Bool) (u : ℝ), 0 ≤ u → ∀ (z b : ℝ), -2 ≤ b → b ≤ 1 →
        ‖hittingAiryKernel h left ⟨1, zero_lt_one⟩ 0 z u‖ ≤
          B * Real.exp (-u) * Real.exp (b * z) := by
  obtain ⟨A, hA, hfree⟩ := h_norm_airyKernel_unit_zero_le
  have hs := upperKernel_intervalMass_summable hL
  refine ⟨A * ∑' n, upperKernel_intervalMass L n,
    mul_nonneg hA (tsum_nonneg fun n => by unfold upperKernel_intervalMass; positivity), ?_⟩
  intro h hbar left u hu z b hb₁ hb₂
  let f (i : h.sites) := hittingAiryIntegrand h left ⟨1, zero_lt_one⟩ 0 z u i
  let μ := gridGaussian h.sites
  let N := Finset.univ.image (fun i : h.sites => ⌊sideDistance left i⌋₊)
  let c := A * Real.exp (-u) * Real.exp (b * z)
  have hc : 0 ≤ c := by dsimp [c]; positivity
  choose M _hMm _hMn hMbound hMexp using fun n : ℕ =>
    exists_upperKernel_grid_max h.sites left ((n : ℝ) + 1) (by positivity)
  let g (n : ℕ) (w : h.sites → ℝ) :=
    Real.exp (upperKernel_intervalExponent L n) * Real.exp (2 * M n w)
  have hfi (i : h.sites) : Integrable (f i) μ :=
    integrable_mqr_hittingAiryIntegrand h left ⟨1, zero_lt_one⟩ 0 z u i
  have hgi (n : ℕ) : Integrable (g n) μ :=
    ((hMexp n 2 (by norm_num)).1).const_mul _
  have hg (n : ℕ) : (∫ w, g n w ∂μ) ≤ upperKernel_intervalMass L n := by
    have hem : 1 ≤ Real.exp (16 * ((n : ℝ) + 1)) := Real.one_le_exp (by positivity)
    dsimp only [g, upperKernel_intervalMass]
    rw [integral_const_mul, Real.exp_add]
    refine (mul_le_mul_of_nonneg_left (hMexp n 2 (by norm_num)).2
      (Real.exp_nonneg _)).trans ?_
    have he : 1 + 2 * Real.exp (4 * (2 : ℝ) ^ 2 * ((n : ℝ) + 1)) ≤
        3 * Real.exp (16 * ((n : ℝ) + 1)) := by
      norm_num
      linarith only [hem]
    exact (mul_le_mul_of_nonneg_left he (Real.exp_nonneg _)).trans_eq (by ring)
  have hpoint (w : h.sites → ℝ) : ‖∑ i, f i w‖ ≤ c * ∑ n ∈ N, g n w := by
    have hzero (i : h.sites) (hi : ¬ mqrHitAt h left i z w) : f i w = 0 := by
      simp only [f, mqrHittingAiryIntegrand_if, ite_eq_right hi]
    by_cases hhit : ∃ i : h.sites, mqrHitAt h left i z w
    · obtain ⟨i, hi⟩ := hhit
      rw [Finset.sum_eq_single i (fun j _ hj => hzero j
        (fun hjhit => hj (upperKernel_hit_unique hjhit hi))) (by simp)]
      let n := ⌊sideDistance left i⌋₊
      have hτn : sideDistance left i ≤ (n : ℝ) + 1 := (Nat.lt_floor_add_one _).le
      refine (upperKernel_hit_integrand_tilt h_airyKernel_unit_neg_eq hA hfree hL h hbar
        hu hb₁ hb₂ hi (Nat.floor_le hi.1) hτn (hMbound n w i hi.1 hτn)).trans ?_
      apply mul_le_mul_of_nonneg_left _ hc
      exact Finset.single_le_sum (f := fun k => g k w)
        (fun k _ => mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _))
        (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
    · rw [Finset.sum_eq_zero (fun i _ => hzero i (fun hi => hhit ⟨i, hi⟩)), norm_zero]
      exact mul_nonneg hc
        (Finset.sum_nonneg fun n _ => mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _))
  have hsum : (∫ w, ∑ i, f i w ∂μ) = hittingAiryKernel h left ⟨1, zero_lt_one⟩ 0 z u := by
    rw [integral_finsetSum _ (fun i _ => hfi i)]
    rfl
  calc
    _ = ‖∫ w, ∑ i, f i w ∂μ‖ := by rw [hsum]
    _ ≤ ∫ w, ‖∑ i, f i w‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ w, c * ∑ n ∈ N, g n w ∂μ := integral_mono
      (integrable_finsetSum _ (fun i _ => hfi i)).norm
      ((integrable_finsetSum _ (fun n _ => hgi n)).const_mul c) hpoint
    _ = c * ∑ n ∈ N, ∫ w, g n w ∂μ := by
      rw [integral_const_mul, integral_finsetSum _ (fun n _ => hgi n)]
    _ ≤ c * ∑' n, upperKernel_intervalMass L n := by
      apply mul_le_mul_of_nonneg_left _ hc
      exact (Finset.sum_le_sum (fun n _ => hg n)).trans
        (hs.sum_le_tsum N (fun n _ => by unfold upperKernel_intervalMass; positivity))
    _ = _ := by dsimp only [c]; ring

end KPZDirectedLandscape.KPZFixedPoint
