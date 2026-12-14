module

public import KPZDirectedLandscape.KPZFixedPoint.Order.GlobalRounding
public import KPZDirectedLandscape.KPZFixedPoint.Recenter.Rightmost
import KPZDirectedLandscape.KPZFixedPoint.Representation.FiniteWedgeCdf
import KPZDirectedLandscape.KPZFixedPoint.SingleWedge.Endpoints
import KPZDirectedLandscape.KPZFixedPoint.Scaling.Rescale
import KPZDirectedLandscape.KPZFixedPoint.UpperSeries.UpperTail

/-!
# Fixed-time marginal endpoints

A site of the wedge supplies a single-wedge comparison for the lower endpoint.
For the upper endpoint, subtract a common height bound and scale to unit time.
The resulting profile is below the affine envelope of slope zero.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace KPZDirectedLandscape.KPZFixedPoint

private theorem weakLaw_finOne_strictMono (x : ℝ) :
    StrictMono (fun _ : Fin 1 => x) := fun _ _ hij =>
  (hij.ne (Subsingleton.elim _ _)).elim

private theorem weakLaw_onePoint_range (h : FiniteWedge) (r : TASEP.Positive) (x b : ℝ) :
    mqrCdfOne h r x b ∈ Icc 0 1 :=
  mqrCdf_mem_Icc h r (fun _ => x) (weakLaw_finOne_strictMono x) (fun _ => b)

private theorem weakLaw_singleWedge_le (h : FiniteWedge) (y : h.sites) (z : ℝ) :
    wedgeValue (singleWedge y (h.height y)) z ≤ wedgeValue h z := by
  classical
  by_cases hz : z = (y : ℝ)
  · subst z
    simp [wedgeValue, singleWedge, y.property]
  · simp [wedgeValue, singleWedge, hz]

theorem weakLaw_marginal_atBot_of_inputs
    (h_mqrCdf_le_of_wedgeValue_le :
      ∀ {m : ℕ} (f g : FiniteWedge) (r : TASEP.Positive)
        (ξ : Fin m → ℝ) (hξ : StrictMono ξ) (b : Fin m → ℝ)
        (_hfg : ∀ x, wedgeValue f x ≤ wedgeValue g x),
        mqrCdf g r ξ hξ b ≤ mqrCdf f r ξ hξ b)
    (h : FiniteWedge) (r : TASEP.Positive) (x : ℝ) :
    Tendsto (mqrCdfOne h r x) atBot (𝓝 0) := by
  obtain ⟨y, hy⟩ := h.nonempty
  let s : h.sites := ⟨y, hy⟩
  let a := h.height s
  have ha : Tendsto (fun b : ℝ => b - a + (x - y) ^ 2 / r.val) atBot atBot := by
    simpa only [id_eq, sub_eq_add_neg, add_assoc] using
      (tendsto_atBot_add_const_right atBot (-a + (x - y) ^ 2 / r.val) tendsto_id)
  have ht := mqrCdfOne_zeroWedge_tendsto_atBot.comp
    (ha.const_mul_atBot (Real.rpow_pos_of_pos r.property (-(1 / 3) : ℝ)))
  have hs : Tendsto (mqrCdfOne (singleWedge y a) r x) atBot (𝓝 0) := by
    simpa only [Function.comp_def, ← mqrCdfOne_singleWedge] using ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hs
    (fun b => (weakLaw_onePoint_range h r x b).1) (fun b => ?_)
  exact h_mqrCdf_le_of_wedgeValue_le (singleWedge y a) h r (fun _ => x)
    (weakLaw_finOne_strictMono x) (fun _ => b) (weakLaw_singleWedge_le h s)

private theorem weakLaw_scaled_height_nonpos (h : FiniteWedge) (q : TASEP.Positive)
    (x a : ℝ) (ha : ∀ y : h.sites, h.height y ≤ a)
    (y : (rescaleWedge q x a h).sites) : (rescaleWedge q x a h).height y ≤ 0 := by
  unfold rescaleWedge
  exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (ha _)) q.property.le

theorem weakLaw_marginal_atTop (h : FiniteWedge) (r : TASEP.Positive) (x : ℝ) :
    Tendsto (mqrCdfOne h r x) atTop (𝓝 1) := by
  classical
  let q : TASEP.Positive := ⟨r.val ^ (1 / 3 : ℝ), Real.rpow_pos_of_pos r.property _⟩
  have hq : q.val ^ 3 = r.val := by
    change (r.val ^ (1 / 3 : ℝ)) ^ (3 : ℕ) = r.val
    rw [← Real.rpow_mul_natCast r.property.le]
    norm_num
  have hr : (⟨q.val ^ 3, pow_pos q.property _⟩ : TASEP.Positive) = r := Subtype.ext hq
  let a := ∑ y : h.sites, |h.height y|
  have ha (y : h.sites) : h.height y ≤ a :=
    (le_abs_self _).trans (Finset.single_le_sum (fun z _ => abs_nonneg (h.height z))
      (Finset.mem_univ y))
  let g := rescaleWedge q x a h
  obtain ⟨C, _, hC⟩ := one_sub_mqrCdfOne_le_exp 0 le_rfl
  have hg (y : g.sites) : g.height y ≤ 0 * |(y : ℝ)| := by
    rw [zero_mul]
    exact weakLaw_scaled_height_nonpos h q x a ha y
  have hu : Tendsto (fun b : ℝ => (b - a) / q.val) atTop atTop := by
    simpa only [id_eq, sub_eq_add_neg] using
      (tendsto_atTop_add_const_right atTop (-a) tendsto_id).atTop_div_const q.property
  have hExp : Tendsto (fun b : ℝ => C * Real.exp (-2 * ((b - a) / q.val))) atTop (𝓝 0) := by
    have hex := Real.tendsto_exp_atBot.comp (hu.const_mul_atTop_of_neg (by norm_num : (-2 : ℝ) < 0))
    simpa only [Function.comp_def, mul_zero] using hex.const_mul C
  have hTail : Tendsto (fun b => 1 - mqrCdfOne h r x b) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hExp
      (Eventually.of_forall fun b => sub_nonneg.mpr (weakLaw_onePoint_range h r x b).2) ?_
    filter_upwards [hu.eventually_ge_atTop 0] with b hb
    rw [← hr, mqrCdfOne_rescale q h x a b]
    exact hC g hg _ hb
  have hOne : Tendsto (fun _ : ℝ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
  simpa only [sub_zero, sub_sub_cancel] using hOne.sub hTail

end KPZDirectedLandscape.KPZFixedPoint
