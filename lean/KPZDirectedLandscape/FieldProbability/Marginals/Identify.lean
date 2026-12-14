module

public import KPZDirectedLandscape.FieldProbability.Evaluation.Marginal
public import Mathlib.MeasureTheory.Measure.Tight

import KPZDirectedLandscape.FieldProbability.Evaluation.LawExt
import KPZDirectedLandscape.FieldProbability.Weak.Polish
import KPZDirectedLandscape.FieldProbability.Weak.Sequence
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric

/-! Weak limits of tight sequences of continuous fields can be identified by their finite
evaluation laws on a dense set. -/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace KPZDirectedLandscape.FieldProbability

/-- A subsequential field-law limit has the finite evaluation law prescribed by the full
sequence's marginal limit. -/
theorem fieldMarginal_eq_of_subseq_tendsto {X : Type*} [TopologicalSpace X]
    {m : ℕ} (a : Fin m → X) {μ : ℕ → ProbabilityMeasure C(X, ℝ)}
    {η : ProbabilityMeasure C(X, ℝ)} {σ : ProbabilityMeasure (Fin m → ℝ)}
    {k : ℕ → ℕ} (hk : StrictMono k) (hlim : Tendsto (μ ∘ k) atTop (𝓝 η))
    (h : Tendsto (fun n => fieldMarginal a (μ n)) atTop (𝓝 σ)) :
    fieldMarginal a η = σ := by
  have hmarginal :
      Tendsto (fun n => fieldMarginal a ((μ ∘ k) n)) atTop (𝓝 (fieldMarginal a η)) :=
    ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hlim
      (continuous_fieldMarginal_eval a)
  exact tendsto_nhds_unique hmarginal (h.comp hk.tendsto_atTop)

/-- Tightness and weak convergence of all finite marginals on a dense set imply
weak convergence of the fields. -/
theorem tendsto_of_tight_of_fieldMarginal_tendsto {X : Type*} [TopologicalSpace X] [T2Space X]
    [LocallyCompactSpace X] [SecondCountableTopology X] {D : Set X} (hD : Dense D)
    {μ : ℕ → ProbabilityMeasure C(X, ℝ)} {ν : ProbabilityMeasure C(X, ℝ)}
    (htight : IsTightMeasureSet (range fun n => (μ n : Measure C(X, ℝ))))
    (h : ∀ (m : ℕ) (a : Fin m → D),
      Tendsto (fun n => fieldMarginal (fun i => (a i : X)) (μ n)) atTop
        (𝓝 (fieldMarginal (fun i => (a i : X)) ν))) :
    Tendsto μ atTop (𝓝 ν) := by
  let : PolishSpace C(X, ℝ) := polishSpace_continuousMap_real X
  apply tendsto_of_tight_of_subseq_eq htight
  intro η k hk hlim
  apply eq_of_fieldMarginal_eq_on_dense hD
  intro m a
  exact fieldMarginal_eq_of_subseq_tendsto (fun i => (a i : X)) hk hlim (h m a)

end KPZDirectedLandscape.FieldProbability
