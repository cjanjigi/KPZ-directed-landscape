module

import all KPZDirectedLandscape.Brownian.Support.CenteredTube
import KPZDirectedLandscape.Brownian.Fdd.Symmetry
import KPZDirectedLandscape.Brownian.Tilt.Window
import Mathlib.MeasureTheory.Measure.WithDensity

/-! Affine window tubes follow from the constant-drift density. The chord of a
continuous template on a fine mesh has a uniform error controlled by its
modulus of continuity. -/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace KPZDirectedLandscape.Brownian

/-- Linear relative template on a compact window. -/
private def supportLine (D : ℝ≥0) (c : ℝ) : C(Icc (0 : ℝ) (D : ℝ), ℝ) :=
  ⟨fun t => c * t.val, continuous_const.mul continuous_subtype_val⟩

private theorem positive_window_of_centered {V W : PathLaw} {m : ℝ}
    (hV : is_two_sided_wiener₂ V) (hW : is_two_sided_brownian 2 m W)
    (s : ℝ) (D : ℝ≥0) {A : Set C(Icc (0 : ℝ) (D : ℝ), ℝ)} (hA : MeasurableSet A)
    (hp : 0 < (V : Measure C(ℝ, ℝ)) (window s D ⁻¹' A)) :
    0 < (W : Measure C(ℝ, ℝ)) (window s D ⁻¹' A) := by
  let e : Icc (0 : ℝ) (D : ℝ) := ⟨D, D.coe_nonneg, le_rfl⟩
  let d (f : C(Icc (0 : ℝ) (D : ℝ), ℝ)) :=
    ENNReal.ofReal (Real.exp (m / 2 * f e - m ^ 2 * D / 4))
  have hd : Measurable d :=
    ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
      ((measurable_const.mul (ContinuousMap.measurable_eval e)).sub measurable_const))
  have hfull : {f | d f ≠ 0} = univ := by
    ext f
    simp only [mem_ofPred_eq, mem_univ, iff_true, d]
    exact (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
  rw [← Measure.map_apply (measurable_window s D) hA] at hp ⊢
  rw [map_window_eq_withDensity hV hW]
  change 0 < ((V : Measure C(ℝ, ℝ)).map (window s D)).withDensity d A
  rw [pos_iff_ne_zero, Ne, withDensity_apply_eq_zero hd, hfull, univ_inter]
  exact hp.ne'

/-- The probability of a tube about any fixed linear relative path is positive. -/
private theorem brownian_affine_tube_pos {V W : PathLaw} {m : ℝ}
    (hV : is_two_sided_wiener₂ V) (hW : is_two_sided_brownian 2 m W)
    (s : ℝ) (D : ℝ≥0) (c : ℝ) {r : ℝ} (hr : 0 < r) :
    0 < (W : Measure C(ℝ, ℝ)) (window s D ⁻¹' supportTube D (supportLine D c) r) := by
  let U := W.map (addDrift (-c))
  have hU : is_two_sided_brownian 2 (m + -c) U :=
    is_two_sided_brownian_map_addDrift hW (-c)
  have hc := positive_window_of_centered hV hU s D (measurableSet_supportTube D 0 r)
    (brownian_centered_tube_pos hV s D hr)
  change 0 < (U : Measure C(ℝ, ℝ)) (window s D ⁻¹' supportTube D 0 r) at hc
  rw [show (U : Measure C(ℝ, ℝ)) = (W : Measure C(ℝ, ℝ)).map (addDrift (-c))
    from ProbabilityMeasure.toMeasure_map W,
    Measure.map_apply (measurable_addDrift _)
      ((measurable_window s D) (measurableSet_supportTube D 0 r))] at hc
  convert hc using 2
  ext f
  change (∀ t : Icc (0 : ℝ) (D : ℝ),
      |f (s + t.val) - f s - c * t.val| < r) ↔
    (∀ t : Icc (0 : ℝ) (D : ℝ),
      |(f (s + t.val) + -c * (s + t.val)) - (f s + -c * s) - 0| < r)
  apply forall_congr'
  intro t
  rw [show (f (s + t.val) + -c * (s + t.val)) - (f s + -c * s) - 0 =
    f (s + t.val) - f s - c * t.val by ring]

/-- A relative chord differs from the original template by less than its cell oscillation bound. -/
private theorem brownian_support_chord_error (g : ℝ → ℝ) {x D u b : ℝ}
    (hD : 0 < D) (hu : u ∈ Icc 0 D)
    (hleft : |g (x + u) - g x| < b) (hright : |g (x + u) - g (x + D)| < b) :
    |(g (x + D) - g x) / D * u - (g (x + u) - g x)| < b := by
  let θ := u / D
  have hθ : 0 ≤ θ := div_nonneg hu.1 hD.le
  have hθ' : 0 ≤ 1 - θ := sub_nonneg.mpr ((div_le_iff₀ hD).2 (by simpa using hu.2))
  have he : (g (x + D) - g x) / D * u - (g (x + u) - g x) =
      (1 - θ) * (g x - g (x + u)) + θ * (g (x + D) - g (x + u)) := by
    dsimp [θ]
    ring
  rw [he]
  refine (abs_add_le _ _).trans_lt ?_
  rw [abs_mul, abs_mul, abs_of_nonneg hθ', abs_of_nonneg hθ, abs_sub_comm (g x),
    abs_sub_comm (g (x + D))]
  have hl := sub_pos.mpr hleft
  have hr := sub_pos.mpr hright
  have h : 0 < (1 - θ) * (b - |g (x + u) - g x|) +
      θ * (b - |g (x + u) - g (x + D)|) := by
    rcases eq_or_lt_of_le hθ with h | h
    · simpa only [← h, sub_zero, one_mul, zero_mul, add_zero] using hl
    · exact add_pos_of_nonneg_of_pos (mul_nonneg hθ' hl.le) (mul_pos h hr)
  linarith only [h]

end KPZDirectedLandscape.Brownian
