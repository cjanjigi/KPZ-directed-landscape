module

public import KPZDirectedLandscape.FieldProbability.Evaluation.Marginal
public import Mathlib.MeasureTheory.Measure.Tight

import KPZDirectedLandscape.FieldProbability.Evaluation.LawExt
import KPZDirectedLandscape.FieldProbability.Marginals.Identify
import KPZDirectedLandscape.FieldProbability.Weak.Polish
import KPZDirectedLandscape.FieldProbability.Weak.Sequence

/-! Tightness supplies a limiting field law from convergence of finite evaluation laws on a
dense set. -/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace KPZDirectedLandscape.FieldProbability

/-- Tightness and convergence of the finite marginals also construct the limiting
field law when only the marginal limits are given. -/
theorem existsUnique_fieldLaw_tendsto_of_tight_of_marginal_tendsto {X : Type*}
    [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
    {D : Set X} (hD : Dense D) (μ : ℕ → ProbabilityMeasure C(X, ℝ))
    (htight : IsTightMeasureSet (range fun n => (μ n : Measure C(X, ℝ))))
    (σ : (m : ℕ) → (Fin m → D) → ProbabilityMeasure (Fin m → ℝ))
    (h : ∀ (m : ℕ) (a : Fin m → D),
      Tendsto (fun n => fieldMarginal (fun i => (a i : X)) (μ n)) atTop (𝓝 (σ m a))) :
    ∃! ν : ProbabilityMeasure C(X, ℝ), Tendsto μ atTop (𝓝 ν) ∧
      ∀ (m : ℕ) (a : Fin m → D), fieldMarginal (fun i => (a i : X)) ν = σ m a := by
  let : PolishSpace C(X, ℝ) := polishSpace_continuousMap_real X
  obtain ⟨ν, k, hk, hlim⟩ := exists_subseq_tendsto_of_tight μ htight
  have hmarginal (m : ℕ) (a : Fin m → D) :
      fieldMarginal (fun i => (a i : X)) ν = σ m a :=
    fieldMarginal_eq_of_subseq_tendsto (fun i => (a i : X)) hk hlim (h m a)
  refine ⟨ν, ⟨?_, hmarginal⟩, ?_⟩
  · apply tendsto_of_tight_of_fieldMarginal_tendsto hD htight
    intro m a
    rw [hmarginal m a]
    exact h m a
  · intro η hη
    apply eq_of_fieldMarginal_eq_on_dense hD
    intro m a
    exact (hη.2 m a).trans (hmarginal m a).symm

end KPZDirectedLandscape.FieldProbability
