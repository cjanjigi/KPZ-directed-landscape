module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-!
# Weak convergence under fixed field readouts

Precomposition covers restriction by a subtype inclusion, translation, and slicing
by a fixed continuous parametrization.
-/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace KPZDirectedLandscape.FieldProbability

/-- Weak convergence implies weak convergence of the law at each fixed point. -/
theorem tendsto_map_field_eval {X : Type*} [TopologicalSpace X]
    {μ : ℕ → ProbabilityMeasure C(X, ℝ)} {ν : ProbabilityMeasure C(X, ℝ)}
    (hμ : Tendsto μ atTop (𝓝 ν)) (a : X) :
    Tendsto (fun n => (μ n).map (fun f => f a)) atTop (𝓝 (ν.map (fun f => f a))) :=
  ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous μ ν hμ (continuous_eval_const a)

/-- Weak convergence implies weak convergence of restrictions and other slices by
precomposition. -/
theorem tendsto_map_field_precomp {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {μ : ℕ → ProbabilityMeasure C(X, ℝ)} {ν : ProbabilityMeasure C(X, ℝ)}
    (hμ : Tendsto μ atTop (𝓝 ν)) (a : C(Y, X)) :
    Tendsto (fun n => (μ n).map (fun f => f.comp a)) atTop
      (𝓝 (ν.map (fun f => f.comp a))) :=
  ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous μ ν hμ
    (ContinuousMap.continuous_precomp a)

end KPZDirectedLandscape.FieldProbability
