module

public import KPZDirectedLandscape.KPZFixedPoint.Clocks.SiteClocks
import KPZDirectedLandscape.TASEP.Law.Defs2
import Mathlib.Algebra.Order.Antidiag.Prod
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Removing idle attempts

In the Poisson series, an operator for (d) idle labels contributes only
the Poisson count of those labels. The binomial coefficient counts their
interleavings with the retained labels.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal

namespace KPZDirectedLandscape.KPZFixedPoint

/-- The contribution of (d) idle labels to the unnormalized operator. -/
noncomputable def clockIdle {X : Type*} (d : ℕ) : Module.End ℝ≥0∞ (X → ℝ≥0∞) :=
  (d : ℝ≥0∞) • 1

theorem clockIdle_apply {X : Type*} (d : ℕ) (f : X → ℝ≥0∞) (x : X) :
    clockIdle d f x = (d : ℝ≥0∞) * f x := rfl

theorem clockSeries_indicator_eq_tsum {A X : Type*} [Fintype A] [Nonempty A]
    [MeasurableSpace A] [MeasurableSingletonClass A] (t : ℝ≥0)
    (step : X → A → X) (x : X) (E : Set X) :
    clockSeries (Fintype.card A) t (clockOperator step) (E.indicator fun _ => 1) x =
      ∑' n : ℕ, poissonMeasure ((Fintype.card A : ℝ≥0) * t) {n} *
        (Measure.pi fun _ : Fin n => (PMF.uniformOfFintype A).toMeasure)
          ((fun labels => (List.ofFn labels).foldl step x) ⁻¹' E) := by
  rw [clockSeries, ← ENNReal.tsum_mul_left]
  apply tsum_congr
  intro n
  rw [clock_vector_measure_apply, ← mul_assoc, clockOperator_pow_apply]
  rw [← clock_poisson_weight (Fintype.card A) Fintype.card_pos, mul_assoc]
  rfl

theorem clockSeries_indicator_toReal {A X : Type*} [Fintype A] [Nonempty A]
    [MeasurableSpace A] [MeasurableSingletonClass A] (t : ℝ≥0)
    (step : X → A → X) (x : X) (E : Set X) :
    (clockSeries (Fintype.card A) t (clockOperator step) (E.indicator fun _ => 1) x).toReal =
      ∑' n : ℕ, (poissonMeasure ((Fintype.card A : ℝ≥0) * t)).real {n} *
        (Measure.pi fun _ : Fin n => (PMF.uniformOfFintype A).toMeasure).real
          ((fun labels => (List.ofFn labels).foldl step x) ⁻¹' E) := by
  rw [clockSeries_indicator_eq_tsum, ENNReal.tsum_toReal_eq]
  · simp only [measureReal_def, ENNReal.toReal_mul]
  · intro n
    exact ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)

theorem clock_law_apply_series {N : ℕ} (hN : 0 < N) (t : ℝ≥0) (y : TASEP.Config N)
    (E : Set (TASEP.Config N)) :
    TASEP.law t y E = clockSeries N t (clockOperator TASEP.attempt)
      (E.indicator fun _ => 1) y := by
  let : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  rw [TASEP.law_apply_of_pos hN t y MeasurableSet.of_discrete]
  simpa only [Fintype.card_fin] using (clockSeries_indicator_eq_tsum t TASEP.attempt y E).symm

private theorem idle_factorial_weight (t : ℝ≥0) (d k l : ℕ) :
    clockWeight t (k + l) * ((k + l).choose k : ℝ≥0∞) * (d : ℝ≥0∞) ^ l =
      clockWeight t k * clockWeight ((d : ℝ≥0) * t) l := by
  have hc : ((k + l).choose k : ℝ≥0∞) * ((k.factorial : ℝ≥0∞) * (l.factorial : ℝ≥0∞)) =
      ((k + l).factorial : ℝ≥0∞) := by
    have hh := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right k l)
    rw [Nat.add_sub_cancel_left, Nat.mul_assoc] at hh
    exact_mod_cast hh
  let a : ℝ≥0∞ := (k.factorial : ℝ≥0∞) * (l.factorial : ℝ≥0∞)
  rw [clockWeight, clockWeight, clockWeight, ENNReal.coe_mul, ENNReal.coe_natCast,
    mul_pow, pow_add, ← hc]
  change ((t : ℝ≥0∞) ^ k * (t : ℝ≥0∞) ^ l) /
      (((k + l).choose k : ℝ≥0∞) * a) * ((k + l).choose k : ℝ≥0∞) * (d : ℝ≥0∞) ^ l = _
  have hc₀ : (((k + l).choose k : ℕ) : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (Nat.le_add_right k l)).ne'
  rw [div_eq_mul_inv, ENNReal.mul_inv (Or.inl hc₀) (Or.inl (ENNReal.natCast_ne_top _))]
  rw [show (t : ℝ≥0∞) ^ k * (t : ℝ≥0∞) ^ l *
        (((k + l).choose k : ℝ≥0∞)⁻¹ * a⁻¹) * ((k + l).choose k : ℝ≥0∞) =
      ((t : ℝ≥0∞) ^ k * (t : ℝ≥0∞) ^ l * a⁻¹) *
        (((k + l).choose k : ℝ≥0∞) * ((k + l).choose k : ℝ≥0∞)⁻¹) by ac_rfl,
    ENNReal.mul_inv_cancel hc₀ (ENNReal.natCast_ne_top _), mul_one]
  rw [show a⁻¹ = (k.factorial : ℝ≥0∞)⁻¹ * (l.factorial : ℝ≥0∞)⁻¹ by
      exact ENNReal.mul_inv (Or.inr (ENNReal.natCast_ne_top _))
        (Or.inl (ENNReal.natCast_ne_top _))]
  simp only [div_eq_mul_inv]
  ring

private theorem idle_poisson_weight (t : ℝ≥0) (d l : ℕ) :
    ENNReal.ofReal (Real.exp (-(d : ℝ) * (t : ℝ))) *
      clockWeight ((d : ℝ≥0) * t) l =
    poissonMeasure ((d : ℝ≥0) * t) {l} := by
  rw [poissonMeasure_singleton, ENNReal.ofReal_div_of_pos (by positivity),
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by positivity)]
  simp only [clockWeight, ENNReal.ofReal_natCast,
    NNReal.coe_mul, NNReal.coe_natCast, neg_mul, div_eq_mul_inv, mul_assoc]
  rw [← NNReal.coe_natCast, ← NNReal.coe_mul, ENNReal.ofReal_coe_nnreal]

private theorem idle_poisson_mass (r : ℝ≥0) : ∑' l : ℕ, poissonMeasure r {l} = 1 := by
  rw [← measure_iUnion (fun _ _ h => Set.disjoint_singleton.mpr h) measurableSet_singleton]
  rw [Set.iUnion_of_singleton, measure_univ]

private theorem idle_weighted_power {X : Type*} (d : ℕ) (t : ℝ≥0)
    (K : Module.End ℝ≥0∞ (X → ℝ≥0∞)) (f : X → ℝ≥0∞) (x : X) (n : ℕ) :
    clockWeight t n * ((K + clockIdle d) ^ n : Module.End ℝ≥0∞ (X → ℝ≥0∞)) f x =
      ∑ p ∈ Finset.antidiagonal n,
        (clockWeight t p.1 * (K ^ p.1) f x) * clockWeight ((d : ℝ≥0) * t) p.2 := by
  have hcomm : Commute K (clockIdle d) := (Commute.one_right K).smul_right _
  rw [hcomm.add_pow']
  simp only [LinearMap.sum_apply, Finset.sum_apply, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p hp
  have hn := Finset.mem_antidiagonal.mp hp
  rw [← Nat.cast_smul_eq_nsmul ℝ≥0∞, LinearMap.smul_apply, Module.End.mul_apply,
    clockIdle, smul_pow, one_pow, LinearMap.smul_apply, Module.End.one_apply, map_smul]
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [← hn]
  calc
    _ = (clockWeight t (p.1 + p.2) * ((p.1 + p.2).choose p.1 : ℝ≥0∞) *
        (d : ℝ≥0∞) ^ p.2) * (K ^ p.1) f x := by ac_rfl
    _ = _ := by rw [idle_factorial_weight]; ac_rfl

theorem clockSeries_add_idle {X : Type*} (a d : ℕ) (t : ℝ≥0)
    (K : Module.End ℝ≥0∞ (X → ℝ≥0∞)) (f : X → ℝ≥0∞) (x : X) :
    clockSeries (a + d) t (K + clockIdle d) f x = clockSeries a t K f x := by
  unfold clockSeries
  simp_rw [idle_weighted_power]
  simp only [← Finset.tsum_subtype]
  let weight (p : ℕ × ℕ) :=
    (clockWeight t p.1 * (K ^ p.1) f x) * clockWeight ((d : ℝ≥0) * t) p.2
  have hsum : (∑' p : Σ n, {p // p ∈ Finset.antidiagonal n}, weight p.2.val) =
      ∑' p : ℕ × ℕ, weight p :=
    Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd.tsum_eq weight
  rw [← ENNReal.tsum_sigma (fun (n : ℕ) (p : Finset.antidiagonal n) => weight p.val),
    hsum, ENNReal.tsum_prod']
  have hexp : -(↑(a + d) : ℝ) * (t : ℝ) = -(a : ℝ) * (t : ℝ) + -(d : ℝ) * (t : ℝ) := by
    push_cast
    ring
  rw [hexp, Real.exp_add, ENNReal.ofReal_mul (Real.exp_nonneg _), mul_assoc]
  congr 1
  rw [← ENNReal.tsum_mul_left]
  apply tsum_congr
  intro k
  rw [← ENNReal.tsum_mul_left]
  simp only [weight]
  conv_lhs =>
    arg 1
    ext l
    rw [mul_left_comm, idle_poisson_weight]
  rw [ENNReal.tsum_mul_left, idle_poisson_mass, mul_one]

theorem clockSeries_comp {X Y : Type*} (d : ℕ) (t : ℝ≥0)
    (K : Module.End ℝ≥0∞ (X → ℝ≥0∞)) (L : Module.End ℝ≥0∞ (Y → ℝ≥0∞))
    (p : X → Y) (hp : ∀ f : Y → ℝ≥0∞, K (f ∘ p) = (L f) ∘ p)
    (f : Y → ℝ≥0∞) (x : X) :
    clockSeries d t K (f ∘ p) x = clockSeries d t L f (p x) := by
  have hp' (n : ℕ) : (K ^ n) (f ∘ p) = ((L ^ n) f) ∘ p := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, ih, hp]
  simp only [clockSeries, hp', Function.comp_apply]

end KPZDirectedLandscape.KPZFixedPoint
