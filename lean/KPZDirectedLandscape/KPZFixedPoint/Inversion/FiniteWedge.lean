module

public import KPZDirectedLandscape.Frozen.Defs.MqrCdf
public import KPZDirectedLandscape.KPZFixedPoint.Order.GlobalRounding
public import KPZDirectedLandscape.KPZFixedPoint.WalkClt.GeometricLaw
import KPZDirectedLandscape.KPZFixedPoint.Inversion.AffineEnvelope
import KPZDirectedLandscape.KPZFixedPoint.Inversion.BelowThreshold
import KPZDirectedLandscape.KPZFixedPoint.Representation.FiniteWedgeCdf
import KPZDirectedLandscape.KPZFixedPoint.Scaling.Rescale
import KPZDirectedLandscape.KPZFixedPoint.Scaling.ScaledHits
import KPZDirectedLandscape.KPZFixedPoint.UpperSeries.UpperTail
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

/-! Strict small-time inversion for finite wedges, with a uniform upper tail for graph restrictions. -/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace KPZDirectedLandscape.KPZFixedPoint

private theorem inversion_rescale_envelope (q : TASEP.Positive) (hq : q.val ≤ 1)
    (h : FiniteWedge) {x a L : ℝ} (hL : 0 ≤ L)
    (hh : ∀ y : h.sites, h.height y ≤ a + L * |y.val - x|) :
    ∀ z : (rescaleWedge q x a h).sites, (rescaleWedge q x a h).height z ≤ L * |z.val| := by
  intro z
  obtain ⟨y, rfl⟩ := (scalingWedgeSite q x a h).surjective z
  rw [scalingWedgeSite_height, scalingWedgeSite_val, abs_div, abs_of_pos (pow_pos q.property _)]
  calc
    (h.height y - a) / q.val ≤ (L * |y.val - x|) / q.val :=
      div_le_div_of_nonneg_right (sub_le_iff_le_add'.mpr (hh y)) q.property.le
    _ = (L * q.val) * (|y.val - x| / q.val ^ 2) := by
      field_simp [q.property.ne']
    _ ≤ L * (|y.val - x| / q.val ^ 2) :=
      mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hL hq) (by positivity)

private theorem inversion_onePoint_upper {x a b L : ℝ} (hab : a < b) (hL : 0 ≤ L) :
    ∃ G : TASEP.Positive → ℝ, Tendsto G positiveAtZero (𝓝 0) ∧
      ∀ᶠ r in positiveAtZero, ∀ h : FiniteWedge,
        (∀ y : h.sites, h.height y ≤ a + L * |y.val - x|) →
        1 - mqrCdfOne h r x b ≤ G r := by
  obtain ⟨C, _, hC⟩ := one_sub_mqrCdfOne_le_exp L hL
  let G (r : TASEP.Positive) := C * Real.exp ((-2 * (b - a)) * r.val ^ (-(1 / 3) : ℝ))
  have harg : Tendsto (fun r : TASEP.Positive => (-2 * (b - a)) * r.val ^ (-(1 / 3) : ℝ))
      positiveAtZero atBot :=
    tendsto_const_nhds.neg_mul_atTop (by linarith) inversion_inverseCubeRoot_tendsto_atTop
  refine ⟨G, ?_, ?_⟩
  · simpa only [G, Function.comp_def, mul_zero] using
      (Real.tendsto_exp_atBot.comp harg).const_mul C
  have hr0 : Tendsto (Subtype.val : TASEP.Positive → ℝ) positiveAtZero (𝓝 (0 : ℝ)) :=
    (show Tendsto (Subtype.val : TASEP.Positive → ℝ) positiveAtZero (𝓝[>] 0) from
      tendsto_comap).mono_right nhdsWithin_le_nhds
  filter_upwards [hr0.eventually_lt_const zero_lt_one] with r hr h hh
  let q : TASEP.Positive := ⟨r.val ^ (1 / 3 : ℝ), Real.rpow_pos_of_pos r.property _⟩
  have hq : q.val ≤ 1 := Real.rpow_le_one r.property.le hr.le (by norm_num)
  have hcubed : q.val ^ 3 = r.val := by
    change (r.val ^ (1 / 3 : ℝ)) ^ (3 : ℕ) = r.val
    rw [← Real.rpow_mul_natCast r.property.le]
    norm_num
  have htime : (⟨q.val ^ 3, pow_pos q.property _⟩ : TASEP.Positive) = r := Subtype.ext hcubed
  have hscale := mqrCdfOne_rescale q h x a b
  rw [htime] at hscale
  rw [hscale]
  have htail := hC (rescaleWedge q x a h) (inversion_rescale_envelope q hq h hL hh)
    ((b - a) / q.val) (div_nonneg (sub_nonneg.mpr hab.le) q.property.le)
  have hthreshold : (b - a) / q.val = (b - a) * r.val ^ (-(1 / 3) : ℝ) := by
    rw [Real.rpow_neg r.property.le]
    exact div_eq_mul_inv _ _
  simpa only [G, hthreshold, mul_assoc] using htail

/-- A common set of observation envelopes bounds the multivariate CDF complements by a
single vanishing function, uniformly over all finite wedges satisfying the envelopes. -/
theorem inversion_one_sub_mqrCdf_uniform {m : ℕ} (ξ : Fin m → ℝ) (hξ : StrictMono ξ)
    (a b L : Fin m → ℝ) (hab : ∀ i, a i < b i) (hL : ∀ i, 0 ≤ L i) :
    ∃ G : TASEP.Positive → ℝ, Tendsto G positiveAtZero (𝓝 0) ∧
      ∀ᶠ r in positiveAtZero, ∀ h : FiniteWedge,
        (∀ i (y : h.sites), h.height y ≤ a i + L i * |y.val - ξ i|) →
        1 - mqrCdf h r ξ hξ b ≤ G r := by
  choose G hG hbound using fun i => inversion_onePoint_upper (x := ξ i) (hab i) (hL i)
  refine ⟨fun r => ∑ i, G i r, ?_, ?_⟩
  · simpa only [Finset.sum_const_zero] using tendsto_finsetSum Finset.univ (fun i _ => hG i)
  have hall := eventually_all.2 hbound
  filter_upwards [hall] with r hr h hh
  exact (one_sub_mqrCdf_le_sum h r ξ hξ b).trans
    (Finset.sum_le_sum fun i _ => hr i h (hh i))

theorem tendsto_mqrCdf_atZero {m : ℕ} (h : FiniteWedge) (ξ : Fin m → ℝ) (hξ : StrictMono ξ)
    (b : Fin m → ℝ) (hb : ∀ i, wedgeValue h (ξ i) ≠ (b i : EReal)) :
    Tendsto (fun r : TASEP.Positive => mqrCdf h r ξ hξ b) positiveAtZero
      (𝓝 (if ∀ i, wedgeValue h (ξ i) < (b i : EReal) then 1 else 0)) := by
  classical
  by_cases habove : ∀ i, wedgeValue h (ξ i) < (b i : EReal)
  · rw [ite_eq_left habove]
    choose a L ha hL henv using fun i => inversion_finiteEnvelope h (ξ i) (b i) (habove i)
    obtain ⟨G, hG, hbound⟩ := inversion_one_sub_mqrCdf_uniform ξ hξ a b L ha hL
    have hzero : Tendsto (fun r : TASEP.Positive => 1 - mqrCdf h r ξ hξ b)
        positiveAtZero (𝓝 0) :=
      squeeze_zero' (Eventually.of_forall fun r => sub_nonneg.mpr (mqrCdf_mem_Icc h r ξ hξ b).2)
        (hbound.mono fun r hr => hr h henv) hG
    simpa only [sub_sub_cancel, sub_zero] using
      (tendsto_const_nhds (x := (1 : ℝ))).sub hzero
  · rw [ite_eq_right habove]
    obtain ⟨i, hi⟩ := not_forall.mp habove
    have hlt : (b i : EReal) < wedgeValue h (ξ i) :=
      lt_of_le_of_ne (le_of_not_gt hi) (hb i).symm
    have hs : ξ i ∈ h.sites := by
      by_contra hn
      rw [wedgeValue, dite_eq_right hn] at hlt
      exact not_lt_bot hlt
    let y : h.sites := ⟨ξ i, hs⟩
    have hsmall : b i < h.height y := by
      simpa only [wedgeValue, dite_eq_left hs, EReal.coe_lt_coe_iff] using hlt
    refine squeeze_zero (fun r => (mqrCdf_mem_Icc h r ξ hξ b).1) (fun r => ?_)
      (inversion_tendsto_singleWedge_below (x := ξ i) hsmall)
    exact (mqrCdf_le_onePoint h r ξ hξ b i).trans (inversion_mqrCdfOne_le_singleWedge h r y (b i))

end KPZDirectedLandscape.KPZFixedPoint
