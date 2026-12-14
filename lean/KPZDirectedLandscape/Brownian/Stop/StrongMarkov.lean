-- Adapted from cjanjigi/KPZ (Chris Janjigian), PathLaws/Markov/Provider/StrongMarkov.lean and PathLaws/Brownian/ProductStrongMarkov.lean at commit 83ea996.
module

public import KPZDirectedLandscape.Brownian.Stop.Deterministic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.BrownianMotion.Basic

import all KPZDirectedLandscape.Brownian.Stop.Dyadic
import KPZDirectedLandscape.FieldProbability.Evaluation.LawExt
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed

/-! The continuous path of Brownian increments after a bounded raw-filtration stop. -/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace KPZDirectedLandscape.Brownian

private theorem map_restrict_postStopIncrementPath_eval {W : ProbabilityMeasure C(ℝ≥0, ℝ)}
    (hW : IsBrownianReal (fun t f => f t) (W : Measure C(ℝ≥0, ℝ)))
    {τ : C(ℝ≥0, ℝ) → ℝ≥0}
    (hτ : IsStoppingTime brownianNaturalFiltration (fun f => (τ f : WithTop ℝ≥0)))
    (T : ℝ≥0) (hbound : ∀ f, τ f ≤ T)
    {A : Set C(ℝ≥0, ℝ)} (hA : MeasurableSet[hτ.measurableSpace] A)
    {m : ℕ} (a : Fin m → ℝ≥0) :
    let eval : C(ℝ≥0, ℝ) → (Fin m → ℝ) := fun f i => f (a i)
    (((W : Measure C(ℝ≥0, ℝ)).restrict A).map (postStopIncrementPath τ)).map eval =
      ((W : Measure C(ℝ≥0, ℝ)) A • (W : Measure C(ℝ≥0, ℝ))).map eval := by
  let μ : Measure C(ℝ≥0, ℝ) := W
  let eval : C(ℝ≥0, ℝ) → (Fin m → ℝ) := fun f i => f (a i)
  let σ : ℕ → C(ℝ≥0, ℝ) → ℝ≥0 := fun n f => brownianDyadicCeil n (τ f)
  have he : Measurable eval := FieldProbability.measurable_fieldMarginal_eval a
  have hm := measurable_postStopIncrementPath hτ
  have hσm (n : ℕ) : Measurable (postStopIncrementPath (σ n)) :=
    measurable_postStopIncrementPath (isStoppingTime_brownianDyadicCeil hτ n)
  have : IsFiniteMeasure (μ A • μ) := ⟨by
    rw [Measure.smul_apply, smul_eq_mul, measure_univ, mul_one]
    exact measure_lt_top μ A⟩
  change ((μ.restrict A).map (postStopIncrementPath τ)).map eval = (μ A • μ).map eval
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro g
  let G (n : ℕ) (f : C(ℝ≥0, ℝ)) := g (eval (postStopIncrementPath (σ n) f))
  let H (f : C(ℝ≥0, ℝ)) := g (eval (postStopIncrementPath τ f))
  have hG (n : ℕ) : Measurable (G n) := g.continuous.measurable.comp (he.comp (hσm n))
  have hlim (f : C(ℝ≥0, ℝ)) : Tendsto (fun n => G n f) atTop (𝓝 (H f)) := by
    refine (g.continuous.tendsto _).comp (tendsto_pi_nhds.2 fun i => ?_)
    have ht := tendsto_brownianDyadicCeil (τ f)
    have hta : Tendsto (fun n => σ n f + a i) atTop (𝓝 (τ f + a i)) :=
      ht.add tendsto_const_nhds
    exact ((f.continuous.tendsto _).comp hta).sub ((f.continuous.tendsto _).comp ht)
  have hDCT : Tendsto (fun n => ∫ f, G n f ∂(μ.restrict A)) atTop
      (𝓝 (∫ f, H f ∂(μ.restrict A))) :=
    tendsto_integral_filter_of_dominated_convergence (fun _ => ‖g‖)
      (Eventually.of_forall fun n => (hG n).aestronglyMeasurable)
      (Eventually.of_forall fun n => ae_of_all _ fun f => g.norm_coe_le_norm _)
      (integrable_const _) (ae_of_all _ hlim)
  have htest (n : ℕ) : ∫ f, G n f ∂(μ.restrict A) = ∫ y, g y ∂((μ A • μ).map eval) := by
    change ∫ f, g ((eval ∘ postStopIncrementPath (σ n)) f) ∂(μ.restrict A) = _
    rw [← integral_map (he.comp (hσm n)).aemeasurable g.continuous.measurable.aestronglyMeasurable,
      ← Measure.map_map he (hσm n), map_restrict_postStopIncrementPath_dyadic hW hτ T hbound n hA]
  rw [Measure.map_map he hm,
    integral_map (he.comp hm).aemeasurable g.continuous.measurable.aestronglyMeasurable]
  exact tendsto_nhds_unique hDCT (tendsto_const_nhds.congr fun n => (htest n).symm)

private theorem map_restrict_postStopIncrementPath {W : ProbabilityMeasure C(ℝ≥0, ℝ)}
    (hW : IsBrownianReal (fun t f => f t) (W : Measure C(ℝ≥0, ℝ)))
    {τ : C(ℝ≥0, ℝ) → ℝ≥0}
    (hτ : IsStoppingTime brownianNaturalFiltration (fun f => (τ f : WithTop ℝ≥0)))
    (T : ℝ≥0) (hbound : ∀ f, τ f ≤ T)
    {A : Set C(ℝ≥0, ℝ)} (hA : MeasurableSet[hτ.measurableSpace] A) :
    ((W : Measure C(ℝ≥0, ℝ)).restrict A).map (postStopIncrementPath τ) =
      (W : Measure C(ℝ≥0, ℝ)) A • (W : Measure C(ℝ≥0, ℝ)) := by
  let μ : Measure C(ℝ≥0, ℝ) := W
  let ν := (μ.restrict A).map (postStopIncrementPath τ)
  change ν = μ A • μ
  by_cases hzero : μ A = 0
  · simp only [ν, Measure.restrict_eq_zero.2 hzero, Measure.map_zero, hzero, zero_smul]
  have hfinite := measure_ne_top μ A
  have hmass : ν univ = μ A := by
    change ((μ.restrict A).map (postStopIncrementPath τ)) univ = μ A
    rw [Measure.map_apply (measurable_postStopIncrementPath hτ) MeasurableSet.univ,
      preimage_univ, Measure.restrict_apply MeasurableSet.univ, univ_inter]
  let Q : ProbabilityMeasure C(ℝ≥0, ℝ) :=
    ⟨(μ A)⁻¹ • ν, ⟨by rw [Measure.smul_apply, smul_eq_mul, hmass,
      ENNReal.inv_mul_cancel hzero hfinite]⟩⟩
  have hQ : Q = W := by
    apply FieldProbability.eq_of_fieldMarginal_eq_on_dense (D := univ) dense_univ
    intro m a
    let x : Fin m → ℝ≥0 := fun i => a i
    let eval : C(ℝ≥0, ℝ) → (Fin m → ℝ) := fun f i => f (x i)
    apply ProbabilityMeasure.toMeasure_injective
    rw [FieldProbability.toMeasure_fieldMarginal, FieldProbability.toMeasure_fieldMarginal]
    change ((μ A)⁻¹ • ν).map eval = μ.map eval
    have he := FieldProbability.measurable_fieldMarginal_eval x
    rw [Measure.map_smul _ he.aemeasurable,
      map_restrict_postStopIncrementPath_eval hW hτ T hbound hA x,
      Measure.map_smul _ he.aemeasurable, smul_smul, ENNReal.inv_mul_cancel hzero hfinite, one_smul]
  have hμ : (μ A)⁻¹ • ν = μ := congrArg ProbabilityMeasure.toMeasure hQ
  calc
    ν = μ A • ((μ A)⁻¹ • ν) := by
      rw [smul_smul, ENNReal.mul_inv_cancel hzero hfinite, one_smul]
    _ = μ A • μ := congrArg (fun ρ => μ A • ρ) hμ

theorem hasLaw_indep_postStopIncrementPath {W : ProbabilityMeasure C(ℝ≥0, ℝ)}
    (hW : IsBrownianReal (fun t f => f t) (W : Measure C(ℝ≥0, ℝ)))
    {τ : C(ℝ≥0, ℝ) → ℝ≥0}
    (hτ : IsStoppingTime brownianNaturalFiltration (fun f => (τ f : WithTop ℝ≥0)))
    (T : ℝ≥0) (hbound : ∀ f, τ f ≤ T) :
    HasLaw (postStopIncrementPath τ) (W : Measure C(ℝ≥0, ℝ)) (W : Measure C(ℝ≥0, ℝ)) ∧
      Indep hτ.measurableSpace
        (MeasurableSpace.comap (postStopIncrementPath τ) inferInstance) (W : Measure C(ℝ≥0, ℝ)) := by
  have hm := measurable_postStopIncrementPath hτ
  have hLaw := map_restrict_postStopIncrementPath hW hτ T hbound
    (A := univ) MeasurableSet.univ
  rw [Measure.restrict_univ, measure_univ, one_smul] at hLaw
  refine ⟨⟨hm.aemeasurable, hLaw⟩, ?_⟩
  rw [Indep_iff]
  rintro A _ hA ⟨B, hB, rfl⟩
  have hr := congrArg (fun (ν : Measure C(ℝ≥0, ℝ)) => ν B)
    (map_restrict_postStopIncrementPath hW hτ T hbound hA)
  rw [Measure.map_apply hm hB, Measure.restrict_apply (hB.preimage hm),
    inter_comm, Measure.smul_apply, smul_eq_mul] at hr
  rw [hr, ← Measure.map_apply hm hB, hLaw]

end KPZDirectedLandscape.Brownian
