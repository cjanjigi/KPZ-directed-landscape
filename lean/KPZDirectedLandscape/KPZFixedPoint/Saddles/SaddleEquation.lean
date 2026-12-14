module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! The exact saddle equation and a short Airy-ray bound for the logarithmic phase. -/

@[expose] public section

namespace KPZDirectedLandscape.KPZFixedPoint

noncomputable def airySaddlePhase (w : ℂ) (x u : ℝ) : ℂ :=
  let atanh := (Complex.log (1 + w) - Complex.log (1 - w)) / 2
  atanh - w - (x : ℂ) * Complex.log (1 - w ^ 2) - (u : ℂ) * atanh

theorem airySaddlePhase_hasDerivAt (w : ℂ) (x u : ℝ) (hw : ‖w‖ < 1) :
    HasDerivAt (fun z => airySaddlePhase z x u)
      ((w ^ 2 + 2 * (x : ℂ) * w - (u : ℂ)) / (1 - w ^ 2)) w := by
  have hp := Complex.mem_slitPlane_of_norm_lt_one hw
  have hm : 1 - w ∈ Complex.slitPlane := by
    simpa only [sub_eq_add_neg] using
      Complex.mem_slitPlane_of_norm_lt_one (z := -w) (by rwa [norm_neg])
  have hs : 1 - w ^ 2 ∈ Complex.slitPlane := by
    rw [sub_eq_add_neg]
    apply Complex.mem_slitPlane_of_norm_lt_one
    rw [norm_neg, norm_pow]
    nlinarith only [hw, norm_nonneg w, mul_nonneg (norm_nonneg w) (sub_nonneg.mpr hw.le)]
  have he := hasDerivAt_id w
  have h₁ := (Complex.hasDerivAt_log hp).comp w (he.const_add (1 : ℂ))
  have h₂ := (Complex.hasDerivAt_log hm).comp w (he.const_sub (1 : ℂ))
  have h₃ := (Complex.hasDerivAt_log hs).comp w ((he.pow 2).const_sub (1 : ℂ))
  have hA := (h₁.sub h₂).div_const 2
  have h := (((hA.sub he).sub (h₃.const_mul (x : ℂ))).sub (hA.const_mul (u : ℂ)))
  convert h using 1
  · rfl
  · have hderiv : (w ^ 2 + 2 * (x : ℂ) * w - (u : ℂ)) / (1 - w ^ 2) =
      (((1 + w)⁻¹ + (1 - w)⁻¹) / 2) - 1 -
        (x : ℂ) * ((1 - w ^ 2)⁻¹ * -(2 * w)) -
        (u : ℂ) * (((1 + w)⁻¹ + (1 - w)⁻¹) / 2) := by
      field_simp [Complex.slitPlane_ne_zero hp, Complex.slitPlane_ne_zero hm,
        Complex.slitPlane_ne_zero hs]
      ring
    simpa using hderiv

private theorem saddle_odd_tail (w : ℂ) (hw : ‖w‖ ≤ 1 / 2) :
    ‖(Complex.log (1 + w) - Complex.log (1 - w)) / 2 - w - w ^ 3 / 3‖
      ≤ ‖w‖ ^ 3 / 12 := by
  let L := Complex.logTaylor 7
  have hp := Complex.norm_log_sub_logTaylor_le 6 (show ‖w‖ < 1 by linarith)
  have hm := Complex.norm_log_sub_logTaylor_le 6 (z := -w) (by rw [norm_neg]; linarith)
  rw [norm_neg, ← sub_eq_add_neg] at hm
  change ‖Complex.log (1 + w) - L w‖ ≤ _ at hp
  change ‖Complex.log (1 - w) - L (-w)‖ ≤ _ at hm
  have hpoly : (L w - L (-w)) / 2 = w + w ^ 3 / 3 + w ^ 5 / 5 := by
    norm_num [L, Complex.logTaylor, Finset.sum_range_succ]
    ring
  have hrewrite :
      (Complex.log (1 + w) - Complex.log (1 - w)) / 2 - w - w ^ 3 / 3 =
        ((Complex.log (1 + w) - L w) - (Complex.log (1 - w) - L (-w))) / 2 +
          w ^ 5 / 5 := by
    linear_combination hpoly
  have hi : (1 - ‖w‖)⁻¹ ≤ 2 := by
    apply (inv_le_iff_one_le_mul₀ (by linarith : 0 < 1 - ‖w‖)).2
    linarith
  have h5 : ‖w‖ ^ 5 ≤ ‖w‖ ^ 3 * (1 / 4) := by
    rw [show (5 : ℕ) = 3 + 2 by decide, pow_add]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    nlinarith only [hw, norm_nonneg w, mul_nonneg (norm_nonneg w) (sub_nonneg.mpr hw)]
  have h7 : ‖w‖ ^ 7 ≤ ‖w‖ ^ 3 * (1 / 16) := by
    calc
      _ = ‖w‖ ^ 5 * ‖w‖ ^ 2 := by ring
      _ ≤ (‖w‖ ^ 3 * (1 / 4)) * (1 / 4) :=
        mul_le_mul h5 (by
          convert pow_le_pow_left₀ (norm_nonneg w) hw 2 using 1
          norm_num) (by positivity) (by positivity)
      _ = _ := by ring
  rw [hrewrite]
  refine (norm_add_le _ _).trans ?_
  rw [norm_div, norm_div, norm_pow]
  norm_num only [Complex.norm_ofNat]
  have hsub := norm_sub_le (Complex.log (1 + w) - L w) (Complex.log (1 - w) - L (-w))
  have hprod := mul_le_mul_of_nonneg_left hi (by positivity : 0 ≤ ‖w‖ ^ 7)
  norm_num at hp hm
  nlinarith only [hp, hm, hsub, hprod, h5, h7, pow_nonneg (norm_nonneg w) 3]

theorem re_airySaddlePhase_ray_le (ρ x u : ℝ) (hρ : 0 ≤ ρ) (hsmall : ρ ≤ 1 / 2)
    (side : Bool) :
    let w : ℂ := (ρ / 2 : ℝ) + Complex.I * ((if side then 1 else -1) * (Real.sqrt 3 / 2) * ρ : ℝ)
    (airySaddlePhase w x u).re ≤ -(ρ ^ 3 / 4) + 2 * |x| * ρ ^ 2 + 2 * |u| * ρ := by
  dsimp only
  set w : ℂ := (ρ / 2 : ℝ) +
    Complex.I * ((if side then 1 else -1) * (Real.sqrt 3 / 2) * ρ : ℝ) with hdef
  have hre : w.re = ρ / 2 := by simp [hdef, Complex.mul_re]
  have him : w.im ^ 2 = 3 * ρ ^ 2 / 4 := by
    have hs : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    cases side <;> simp only [hdef, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
      Complex.I_re, Complex.I_im, Complex.ofReal_re, zero_mul, one_mul, zero_add,
      Bool.false_eq_true, ↓reduceIte] <;> simp only [mul_pow, div_pow, hs] <;> ring
  have hn : ‖w‖ = ρ := by
    have hs : ‖w‖ ^ 2 = ρ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply, hre]
      nlinarith only [him]
    exact (sq_eq_sq₀ (norm_nonneg _) hρ).mp hs
  have hc : (w ^ 3).re = -ρ ^ 3 := by
    rw [pow_succ, pow_two, Complex.mul_re, Complex.mul_re, Complex.mul_im, hre]
    nlinarith only [congrArg (fun t : ℝ => t * ρ) him]
  let A := (Complex.log (1 + w) - Complex.log (1 - w)) / 2
  have hA : ‖A‖ ≤ 2 * ρ := by
    have hp := Complex.norm_log_one_add_half_le_self (z := w) (by rwa [hn])
    have hm := Complex.norm_log_one_add_half_le_self (z := -w) (by rwa [norm_neg, hn])
    rw [norm_neg, hn, ← sub_eq_add_neg] at hm
    rw [hn] at hp
    have ht := norm_sub_le (Complex.log (1 + w)) (Complex.log (1 - w))
    dsimp only [A]
    rw [norm_div, Complex.norm_ofNat]
    linarith only [hp, hm, ht, hρ]
  have hlog : ‖Complex.log (1 - w ^ 2)‖ ≤ 2 * ρ ^ 2 := by
    have hs : ρ ^ 2 ≤ 1 / 2 := by
      nlinarith only [hsmall, hρ, mul_nonneg hρ (sub_nonneg.mpr hsmall)]
    have hb := Complex.norm_log_one_add_half_le_self (z := -(w ^ 2)) (by
      rwa [norm_neg, norm_pow, hn])
    rw [← sub_eq_add_neg, norm_neg, norm_pow, hn] at hb
    nlinarith only [hb, sq_nonneg ρ]
  have ht := (Complex.re_le_norm (A - w - w ^ 3 / 3)).trans
    (saddle_odd_tail w (hn ▸ hsmall))
  have hthird : (w ^ 3 / 3).re = -ρ ^ 3 / 3 := by
    rw [← Complex.ofReal_ofNat, Complex.div_ofReal_re, hc]
  rw [Complex.sub_re, Complex.sub_re, hthird, hn] at ht
  have hterm (c : ℝ) (z : ℂ) : -((c : ℂ) * z).re ≤ |c| * ‖z‖ := by
    rw [← Complex.neg_re, ← neg_mul]
    exact (Complex.re_le_norm _).trans_eq (by rw [norm_mul, norm_neg, Complex.norm_real,
      Real.norm_eq_abs])
  have hx := (hterm x _).trans (mul_le_mul_of_nonneg_left hlog (abs_nonneg x))
  have hu := (hterm u A).trans (mul_le_mul_of_nonneg_left hA (abs_nonneg u))
  change (A - w - (x : ℂ) * Complex.log (1 - w ^ 2) - (u : ℂ) * A).re ≤ _
  simp only [Complex.sub_re]
  linarith only [ht, hx, hu, pow_nonneg hρ 3]

end KPZDirectedLandscape.KPZFixedPoint
