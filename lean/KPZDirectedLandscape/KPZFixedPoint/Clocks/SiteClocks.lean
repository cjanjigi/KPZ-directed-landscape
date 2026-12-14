module

public import KPZDirectedLandscape.TASEP.Law.Defs
public import Mathlib.Algebra.Module.End
public import Mathlib.Data.Finset.Interval
import Mathlib.MeasureTheory.Measure.Basic

/-!
# Finite-box site clocks

The conditional word of clock rings consists of independent uniform sites.
The Poisson mass cancels the normalization of the finite word experiment.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace KPZDirectedLandscape.KPZFixedPoint

local instance siteClockListMeasurableSpace : MeasurableSpace (List ℤ) := ⊤

/-- The superposition of rate-one clock rings at the sites of a finite box. -/
noncomputable def heightClockLaw (S : Finset ℤ) (t : ℝ≥0) : Measure (List ℤ) := by
  classical
  exact if h : S.Nonempty then
    letI : Nonempty S := by
      obtain ⟨x, hx⟩ := h
      exact ⟨⟨x, hx⟩⟩
    Measure.sum fun n : ℕ =>
      poissonMeasure ((S.card : ℝ≥0) * t) {n} •
        (Measure.pi fun _ : Fin n => (PMF.uniformOfFintype S).toMeasure).map
          (fun a => List.ofFn (fun j => (a j).val))
  else Measure.dirac []

/-- The unnormalized one-ring operator acting on nonnegative observables. -/
noncomputable def clockOperator {A X : Type*} [Fintype A] (step : X → A → X) :
    Module.End ℝ≥0∞ (X → ℝ≥0∞) where
  toFun f x := ∑ a, f (step x a)
  map_add' f g := by
    funext x
    exact Finset.sum_add_distrib
  map_smul' r f := by
    funext x
    exact (Finset.mul_sum _ _ _).symm

theorem clockOperator_apply {A X : Type*} [Fintype A] (step : X → A → X)
    (f : X → ℝ≥0∞) (x : X) :
    clockOperator step f x = ∑ a, f (step x a) := rfl

theorem clockOperator_pow_apply {A X : Type*} [Fintype A] (step : X → A → X)
    (f : X → ℝ≥0∞) (x : X) (n : ℕ) :
    (clockOperator step ^ n) f x =
      ∑ a : Fin n → A, f ((List.ofFn a).foldl step x) := by
  induction n generalizing x with
  | zero =>
    simp only [pow_zero, Module.End.one_apply]
    let : Unique (Fin 0 → A) := ⟨⟨fun i => Fin.elim0 i⟩, fun a => by funext i; exact Fin.elim0 i⟩
    rw [Finset.univ_unique, Finset.sum_singleton, List.ofFn_zero, List.foldl_nil]
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply, clockOperator_apply]
    simp_rw [ih]
    rw [← Fintype.sum_prod_type (fun p : A × (Fin n → A) => f ((List.ofFn p.2).foldl step (step x p.1)))]
    refine Fintype.sum_equiv (Fin.consEquiv fun _ : Fin (n + 1) => A) _ _ ?_
    rintro ⟨a, b⟩
    change f ((List.ofFn b).foldl step (step x a)) =
      f ((List.ofFn (Fin.cons a b)).foldl step x)
    rw [List.ofFn_succ, List.foldl_cons, Fin.cons_zero]
    rfl

/-- The coefficient of the unnormalized (n)-ring operator. -/
noncomputable def clockWeight (t : ℝ≥0) (n : ℕ) : ℝ≥0∞ :=
  (t : ℝ≥0∞) ^ n / (n.factorial : ℝ≥0∞)

/-- The finite clock expectation, expressed by its nonnegative series. -/
noncomputable def clockSeries {X : Type*} (d : ℕ) (t : ℝ≥0)
    (K : Module.End ℝ≥0∞ (X → ℝ≥0∞)) (f : X → ℝ≥0∞) (x : X) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-(d : ℝ) * (t : ℝ))) *
    ∑' n, clockWeight t n * (K ^ n) f x

theorem clock_poisson_weight (d : ℕ) (hd : 0 < d) (t : ℝ≥0) (n : ℕ) :
    poissonMeasure ((d : ℝ≥0) * t) {n} * ((d : ℝ≥0∞)⁻¹) ^ n =
      ENNReal.ofReal (Real.exp (-(d : ℝ) * (t : ℝ))) * clockWeight t n := by
  rw [poissonMeasure_singleton, clockWeight, ENNReal.ofReal_div_of_pos (by positivity),
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by positivity)]
  simp only [NNReal.coe_mul, NNReal.coe_natCast, ← neg_mul, ENNReal.ofReal_natCast]
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast,
    ENNReal.ofReal_coe_nnreal, mul_pow]
  have hd0 : (d : ℝ≥0∞) ≠ 0 := by positivity
  have hdT : (d : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top d
  calc
    _ = (ENNReal.ofReal (Real.exp (-(d : ℝ) * (t : ℝ))) *
        ((t : ℝ≥0∞) ^ n / (n.factorial : ℝ≥0∞))) *
        (((d : ℝ≥0∞) * (d : ℝ≥0∞)⁻¹) ^ n) := by
          rw [mul_pow, div_eq_mul_inv, div_eq_mul_inv]
          ring
    _ = _ := by rw [ENNReal.mul_inv_cancel hd0 hdT, one_pow, mul_one]

theorem clock_vector_measure_apply {A : Type*} [Fintype A] [Nonempty A] [MeasurableSpace A]
    [MeasurableSingletonClass A] (n : ℕ) (E : Set (Fin n → A)) :
    (Measure.pi fun _ : Fin n => (PMF.uniformOfFintype A).toMeasure) E =
      ((Fintype.card A : ℝ≥0∞)⁻¹) ^ n *
        ∑ a : Fin n → A, E.indicator (fun _ => (1 : ℝ≥0∞)) a := by
  classical
  let F : Finset (Fin n → A) := Finset.univ.filter (· ∈ E)
  have hF : (F : Set (Fin n → A)) = E := by ext a; simp [F]
  rw [← hF, ← MeasureTheory.sum_measure_singleton]
  simp only [Measure.pi_singleton, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    PMF.uniformOfFintype_apply, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    Finset.mul_sum, Set.indicator, Finset.sum_filter, F]
  apply Finset.sum_congr rfl
  intro a _
  split <;> simp_all

theorem heightClockLaw_apply_series (S : Finset ℤ) (hS : S.Nonempty) (t : ℝ≥0)
    (E : Set (List ℤ)) :
    heightClockLaw S t E =
      clockSeries S.card t (clockOperator fun s (a : S) => s ++ [a.val])
        (E.indicator fun _ => 1) [] := by
  classical
  let : Nonempty S := ⟨⟨hS.choose, hS.choose_spec⟩⟩
  have hE : MeasurableSet E := trivial
  rw [heightClockLaw, dite_eq_left hS, Measure.sum_apply _ hE, clockSeries, ← ENNReal.tsum_mul_left]
  apply tsum_congr
  intro n
  rw [Measure.smul_apply, smul_eq_mul, Measure.map_apply_of_aemeasurable
      Measurable.of_discrete.aemeasurable hE, clock_vector_measure_apply,
    ← mul_assoc, Fintype.card_coe, clock_poisson_weight _ hS.card_pos,
    mul_assoc, clockOperator_pow_apply]
  congr 2
  apply Finset.sum_congr rfl
  intro a _
  have aux (s : List ℤ) (l : List S) :
      l.foldl (fun s a => s ++ [a.val]) s = s ++ l.map Subtype.val := by
    induction l generalizing s with
    | nil => simp
    | cons a l ih => simp only [List.foldl_cons, ih, List.map_cons, List.append_assoc,
        List.singleton_append]
  rw [aux, List.nil_append, List.map_ofFn]
  rfl

end KPZDirectedLandscape.KPZFixedPoint
