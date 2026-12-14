module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-! # Absolute tails under a family of probability laws

The excess-moment estimate and the uniform bound on the full absolute integrals
serve the expectation transfer at landscape lines 143–146 and 1046–1057.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace KPZDirectedLandscape.FieldProbability

/-- Uniform integrability of a continuous observable under a family of laws,
expressed by its absolute tail integrals. -/
@[expose] def UniformlyIntegrableLaws {X ι : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [BorelSpace X] (μ : ι → ProbabilityMeasure X) (g : C(X, ℝ)) : Prop :=
  ∀ ε : ℝ≥0∞, 0 < ε → ∃ R : ℝ, 0 ≤ R ∧ ∀ i,
    ∫⁻ x in {x | R < |g x|}, ENNReal.ofReal |g x| ∂(μ i : Measure X) ≤ ε

private theorem abs_le_inv_rpow_mul_rpow {a R p : ℝ} (hR : 0 < R) (ha : R < a)
    (hp : 1 < p) : a ≤ (R ^ (p - 1))⁻¹ * a ^ p := by
  have ha0 : 0 < a := hR.trans ha
  have hpow := Real.rpow_le_rpow hR.le ha.le (sub_nonneg.mpr hp.le)
  rw [Real.rpow_sub ha0, Real.rpow_one] at hpow
  rw [inv_mul_eq_div, le_div_iff₀ (Real.rpow_pos_of_pos hR _)]
  simpa only [mul_comm a] using (le_div_iff₀ ha0).mp hpow

private theorem moment_tail_le {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [BorelSpace X] (μ : Measure X) (g : C(X, ℝ)) {p R : ℝ} (hp : 1 < p) (hR : 0 < R) :
    ∫⁻ x in {x | R < |g x|}, ENNReal.ofReal |g x| ∂μ ≤
      ENNReal.ofReal ((R ^ (p - 1))⁻¹) * ∫⁻ x, ENNReal.ofReal (|g x| ^ p) ∂μ := by
  let s : Set X := {x | R < |g x|}
  have hs : MeasurableSet s := measurableSet_lt measurable_const g.continuous.abs.measurable
  have hmeas : Measurable (fun x => ENNReal.ofReal (|g x| ^ p)) :=
    ENNReal.measurable_ofReal.comp (g.continuous.abs.measurable.pow_const p)
  calc
    ∫⁻ x in s, ENNReal.ofReal |g x| ∂μ ≤
        ∫⁻ x in s, ENNReal.ofReal ((R ^ (p - 1))⁻¹) * ENNReal.ofReal (|g x| ^ p) ∂μ := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem hs] with x hx
      rw [← ENNReal.ofReal_mul (inv_nonneg.mpr (Real.rpow_nonneg hR.le _))]
      exact ENNReal.ofReal_le_ofReal (abs_le_inv_rpow_mul_rpow hR hx hp)
    _ ≤ ∫⁻ x, ENNReal.ofReal ((R ^ (p - 1))⁻¹) * ENNReal.ofReal (|g x| ^ p) ∂μ :=
      lintegral_mono' Measure.restrict_le_self le_rfl
    _ = _ := lintegral_const_mul _ hmeas

/-- A uniform positive excess moment implies uniform integrability. -/
theorem uniformlyIntegrableLaws_of_moment_bound {X ι : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [BorelSpace X] {μ : ι → ProbabilityMeasure X} {g : C(X, ℝ)}
    (p : ℝ) (hp : 1 < p) (M : ℝ≥0)
    (hM : ∀ i, ∫⁻ x, ENNReal.ofReal (|g x| ^ p) ∂(μ i : Measure X) ≤ M) :
    UniformlyIntegrableLaws μ g := by
  intro ε hε
  by_cases htop : ε = ⊤
  · subst ε
    exact ⟨0, le_rfl, fun _ => le_top⟩
  have hεreal : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' htop
  let A : ℝ := (M : ℝ) / ε.toReal
  let R : ℝ := max 1 (A ^ (1 / (p - 1)))
  have hA : 0 ≤ A := div_nonneg M.coe_nonneg hεreal.le
  have hR : 0 < R := zero_lt_one.trans_le (le_max_left _ _)
  have hp' : 0 < p - 1 := sub_pos.mpr hp
  have hpow : A ≤ R ^ (p - 1) := by
    calc
      A = (A ^ (1 / (p - 1))) ^ (p - 1) := by
        rw [← Real.rpow_mul hA, div_mul_cancel₀ _ hp'.ne', Real.rpow_one]
      _ ≤ R ^ (p - 1) :=
        Real.rpow_le_rpow (Real.rpow_nonneg hA _) (le_max_right _ _) hp'.le
  have hbound : (R ^ (p - 1))⁻¹ * (M : ℝ) ≤ ε.toReal := by
    rw [inv_mul_eq_div, div_le_iff₀ (Real.rpow_pos_of_pos hR _), mul_comm]
    exact (div_le_iff₀ hεreal).mp hpow
  refine ⟨R, hR.le, fun i => (moment_tail_le (μ i) g hp hR).trans ?_⟩
  calc
    ENNReal.ofReal ((R ^ (p - 1))⁻¹) *
        (∫⁻ x, ENNReal.ofReal (|g x| ^ p) ∂(μ i : Measure X)) ≤
        ENNReal.ofReal ((R ^ (p - 1))⁻¹) * (M : ℝ≥0∞) :=
      mul_le_mul_right (hM i) _
    _ = ENNReal.ofReal ((R ^ (p - 1))⁻¹ * (M : ℝ)) := by
      rw [ENNReal.ofReal_mul (inv_nonneg.mpr (Real.rpow_nonneg hR.le _)),
        ENNReal.ofReal_coe_nnreal]
    _ ≤ ε := (ENNReal.ofReal_le_ofReal hbound).trans_eq (ENNReal.ofReal_toReal htop)

/-- The absolute first moments of a uniformly integrable family have a common finite bound. -/
theorem UniformlyIntegrableLaws.exists_lintegral_abs_le {X ι : Type*}
    [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    {μ : ι → ProbabilityMeasure X} {g : C(X, ℝ)} (hui : UniformlyIntegrableLaws μ g) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ i, ∫⁻ x, ENNReal.ofReal |g x| ∂(μ i : Measure X) ≤ ENNReal.ofReal B := by
  obtain ⟨R, hR, htail⟩ := hui 1 zero_lt_one
  let s : Set X := {x | R < |g x|}
  have hs : MeasurableSet s := measurableSet_lt measurable_const g.continuous.abs.measurable
  refine ⟨R + 1, add_nonneg hR zero_le_one, fun i => ?_⟩
  have hbody : ∫⁻ x in sᶜ, ENNReal.ofReal |g x| ∂(μ i : Measure X) ≤ ENNReal.ofReal R :=
    calc
      ∫⁻ x in sᶜ, ENNReal.ofReal |g x| ∂(μ i : Measure X) ≤
          ∫⁻ _ in sᶜ, ENNReal.ofReal R ∂(μ i : Measure X) := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem hs.compl] with x hx
        exact ENNReal.ofReal_le_ofReal (le_of_not_gt hx)
      _ ≤ ∫⁻ _, ENNReal.ofReal R ∂(μ i : Measure X) :=
        lintegral_mono' Measure.restrict_le_self le_rfl
      _ = ENNReal.ofReal R := by rw [lintegral_const, measure_univ, mul_one]
  rw [← lintegral_add_compl _ hs, ENNReal.ofReal_add hR zero_le_one, ENNReal.ofReal_one]
  exact (add_le_add (htail i) hbody).trans_eq (add_comm _ _)

end KPZDirectedLandscape.FieldProbability
