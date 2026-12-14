module

public import KPZDirectedLandscape.Fredholm.Core.Defs
public import KPZDirectedLandscape.Fredholm.Thresholds.Measure
public import KPZDirectedLandscape.Fredholm.Weights.Summability
public import KPZDirectedLandscape.Frozen.Defs.FredholmMeasure
public import KPZDirectedLandscape.KPZFixedPoint.Recenter.Rightmost
import KPZDirectedLandscape.Fredholm.Envelope.Admissible
import KPZDirectedLandscape.KPZFixedPoint.Domains.JointMeasurability
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Integral.Prod

/-! The paired exponential weight and the orderwise Hadamard bound on one open
threshold half-line, in the Fredholm series convention of MQR (4.7) and (A.1). -/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace KPZDirectedLandscape.KPZFixedPoint

open Fredholm

private theorem upperSeries_measure (b : ℝ) :
    fredholmMeasure (fun _ : Fin 1 => b) =
      (Measure.count : Measure (Fin 1)).prod (volume.restrict (Ioi b)) := by
  rw [← Measure.restrict_univ (μ := (Measure.count : Measure (Fin 1))),
    Measure.prod_restrict]
  unfold fredholmMeasure
  congr 1
  ext p
  simp

private theorem upperSeries_halfLine (b : ℝ) :
    IntegrableOn (fun x : ℝ => Real.exp (-(2 * x))) (Ioi b) ∧
      (∫ x : ℝ in Ioi b, Real.exp (-(2 * x))) = Real.exp (-2 * b) / 2 := by
  let g : ℝ → ℝ := (Ioi (2 * b)).indicator (fun x => Real.exp (-x))
  have hg : (Ioi b).indicator (fun x : ℝ => Real.exp (-(2 * x))) = fun x => g (2 * x) := by
    funext x
    have hm : 2 * x ∈ Ioi (2 * b) ↔ x ∈ Ioi b :=
      mul_lt_mul_iff_right₀ (by norm_num : (0 : ℝ) < 2)
    by_cases hx : x ∈ Ioi b
    · rw [indicator_of_mem hx, show g (2 * x) = Real.exp (-(2 * x)) from
        indicator_of_mem (hm.mpr hx) _]
    · rw [indicator_of_notMem hx, show g (2 * x) = 0 from
        indicator_of_notMem (fun h => hx (hm.mp h)) _]
  refine ⟨?_, ?_⟩
  · rw [← integrable_indicator_iff measurableSet_Ioi, hg]
    have hgInt : Integrable g :=
      (integrable_indicator_iff measurableSet_Ioi).2 (integrableOn_exp_neg_Ioi (2 * b))
    exact hgInt.comp_mul_left' (by norm_num)
  · rw [← integral_indicator measurableSet_Ioi, hg, Measure.integral_comp_mul_left,
      show (∫ x, g x) = Real.exp (-(2 * b)) by
        dsimp only [g]
        rw [integral_indicator measurableSet_Ioi, integral_exp_neg_Ioi]]
    rw [abs_of_nonneg (by positivity), smul_eq_mul, neg_mul]
    ring

private theorem upperSeries_weight (C b : ℝ) :
    Integrable (fun x : Fin 1 × ℝ => C * Real.exp (-x.2) * Real.exp (-x.2))
        (fredholmMeasure (fun _ => b)) ∧
      (∫ x : Fin 1 × ℝ, C * Real.exp (-x.2) * Real.exp (-x.2)
          ∂fredholmMeasure (fun _ => b)) = C / 2 * Real.exp (-2 * b) := by
  have hexp (x : ℝ) : C * Real.exp (-x) * Real.exp (-x) = C * Real.exp (-(2 * x)) := by
    rw [mul_assoc, ← Real.exp_add, show -x + -x = -(2 * x) by ring]
  simp_rw [hexp, upperSeries_measure]
  obtain ⟨hi, hm⟩ := upperSeries_halfLine b
  refine ⟨(hi.const_mul C).comp_snd _, ?_⟩
  rw [integral_const_mul, integral_fun_snd (fun x : ℝ => Real.exp (-(2 * x))), hm]
  simp [measureReal_def]
  ring

/-- A certified threshold kernel for the one-point series, with the localized
Hadamard bound at every order. -/
theorem upperSeries_kernel_majorant (h : FiniteWedge) {C b : ℝ} (hC : 0 ≤ C) (hb : 0 ≤ b)
    (hbound : ∀ u v : ℝ, 0 ≤ u → 0 ≤ v →
      ‖mqrExtendedKernel h ⟨1, zero_lt_one⟩ (fun _ : Fin 1 => 0)
          (fun _ _ hij => (hij.ne (Subsingleton.elim _ _)).elim) (0, u) (0, v)‖ ≤
        C * Real.exp (-(u + v))) :
    letI : SigmaFinite (fredholmMeasure (fun _ : Fin 1 => b)) :=
      sigmaFinite_fredholmMeasure (fun _ => b)
    ∃ K : Kernel ℝ (fredholmMeasure (fun _ : Fin 1 => b)),
      mqrCdfOne h ⟨1, zero_lt_one⟩ 0 b = detOneSub K ∧
        ∀ k, ‖term K k‖ ≤ hadamardMajorant (C / 2 * Real.exp (-2 * b)) k := by
  let β : Fin 1 → ℝ := fun _ => b
  let : SigmaFinite (fredholmMeasure β) := sigmaFinite_fredholmMeasure β
  let ξ : Fin 1 → ℝ := fun _ => 0
  let hξ : StrictMono ξ := fun _ _ hij => (hij.ne (Subsingleton.elim _ _)).elim
  let Q := mqrExtendedKernel h ⟨1, zero_lt_one⟩ ξ hξ
  let S := thresholdSet β ×ˢ thresholdSet β
  let F := S.indicator (Function.uncurry Q)
  let K' (u v : Fin 1 × ℝ) := F (u, v)
  have hS := measurableSet_thresholdSet β
  have hF : Measurable F :=
    (measurable_mqrExtendedKernel h ⟨1, zero_lt_one⟩ ξ hξ).indicator (hS.prod hS)
  let a (x : Fin 1 × ℝ) := C * Real.exp (-x.2)
  let c (x : Fin 1 × ℝ) := Real.exp (-x.2)
  have ha (x) : 0 ≤ a x := mul_nonneg hC (Real.exp_pos _).le
  have hc (x) : 0 ≤ c x := (Real.exp_pos _).le
  obtain ⟨hi, hm⟩ := upperSeries_weight C b
  have hK (u v) : ‖K' u v‖ ≤ a u * c v := by
    change ‖S.indicator (Function.uncurry Q) (u, v)‖ ≤ a u * c v
    by_cases huv : (u, v) ∈ S
    · have hu : b < u.2 := huv.1
      have hv : b < v.2 := huv.2
      rw [indicator_of_mem huv]
      have hentry : Q u v = Q (0, u.2) (0, v.2) := by
        rw [show u = (0, u.2) from Prod.ext (Subsingleton.elim _ _) rfl,
          show v = (0, v.2) from Prod.ext (Subsingleton.elim _ _) rfl]
      change ‖Q u v‖ ≤ a u * c v
      rw [hentry]
      simpa only [a, c, neg_add, Real.exp_add, mul_assoc] using
        hbound u.2 v.2 (hb.trans hu.le) (hb.trans hv.le)
    · rw [indicator_of_notMem huv, norm_zero]
      exact mul_nonneg (ha u) (hc v)
  have hInt : Integrable (fun x => a x * c x) (fredholmMeasure β) := hi
  let K : Kernel ℝ (fredholmMeasure β) :=
    ⟨K', isAdmissible_of_bound hF.stronglyMeasurable ha hc hInt hK⟩
  have hrestrict : ∀ᵐ u ∂fredholmMeasure β, u ∈ thresholdSet β := ae_restrict_mem hS
  have hminor (k : ℕ) :
      minor (k := k) Q =ᵐ[tupleMeasure (fredholmMeasure β) k] minor K.val := by
    have hcoords : ∀ᵐ z ∂tupleMeasure (fredholmMeasure β) k, ∀ i, z i ∈ thresholdSet β :=
      ae_all_iff.mpr fun i =>
        (Measure.quasiMeasurePreserving_eval (fun _ : Fin k => fredholmMeasure β) i).ae hrestrict
    filter_upwards [hcoords] with z hz
    refine congrArg Matrix.det ?_
    ext i j
    change Q (z i) (z j) = S.indicator (Function.uncurry Q) (z i, z j)
    exact (indicator_of_mem (show (z i, z j) ∈ S from ⟨hz i, hz j⟩)
      (Function.uncurry Q)).symm
  refine ⟨K, ?_, ?_⟩
  · unfold mqrCdfOne mqrCdf detOneSub
    apply tsum_congr
    intro k
    change (-1 : ℝ) ^ k / (k.factorial : ℝ) * (∫ z, minor Q z ∂tupleMeasure _ k) =
      (-1 : ℝ) ^ k / (k.factorial : ℝ) * (∫ z, minor K.val z ∂tupleMeasure _ k)
    rw [integral_congr_ae (hminor k)]
  · intro k
    have hmajor := abs_minor_integral_div_factorial_le (K := K) ha hc hInt hK k
    rw [show (∫ x, a x * c x ∂fredholmMeasure β) = _ from hm] at hmajor
    have hfac : 0 ≤ (k.factorial : ℝ) := Nat.cast_nonneg _
    conv_lhs =>
      simp only [term, norm_mul, norm_div, norm_pow, norm_neg, norm_one, one_pow,
        Real.norm_of_nonneg hfac, div_mul_eq_mul_div, one_mul]
    exact (div_le_div_of_nonneg_right (norm_integral_le_integral_norm _) hfac).trans hmajor

end KPZDirectedLandscape.KPZFixedPoint
