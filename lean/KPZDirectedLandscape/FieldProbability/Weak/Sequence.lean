module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Measure.Tight
public import Mathlib.Topology.MetricSpace.Polish

import KPZDirectedLandscape.FieldProbability.Weak.Prokhorov
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.Topology.Sequences

/-! Strictly increasing subsequence extraction and the unique-limit criterion for tight sequences
of probability laws. -/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace KPZDirectedLandscape.FieldProbability

/-- A tight sequence has a weakly convergent subsequence. -/
theorem exists_subseq_tendsto_of_tight {X : Type*}
    [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    (μ : ℕ → ProbabilityMeasure X) (htight : IsTightMeasureSet (range fun n =>
      (μ n : Measure X))) :
    ∃ (ν : ProbabilityMeasure X) (k : ℕ → ℕ), StrictMono k ∧
      Tendsto (μ ∘ k) atTop (𝓝 ν) := by
  rw [range_comp' (fun law : ProbabilityMeasure X => (law : Measure X)) μ] at htight
  have hcompact : IsCompact (closure (range μ)) :=
    (isTightMeasureSet_iff_isCompact_probabilityClosure (range μ)).mp htight
  obtain ⟨ν, _, k, hk, hlim⟩ :=
    hcompact.tendsto_subseq (fun n => subset_closure (mem_range_self n))
  exact ⟨ν, k, hk, hlim⟩

/-- A tight sequence with just one possible subsequential limit converges to it. -/
theorem tendsto_of_tight_of_subseq_eq {X : Type*}
    [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    {μ : ℕ → ProbabilityMeasure X} {ν : ProbabilityMeasure X}
    (htight : IsTightMeasureSet (range fun n => (μ n : Measure X)))
    (huniq : ∀ (η : ProbabilityMeasure X) (k : ℕ → ℕ), StrictMono k →
      Tendsto (μ ∘ k) atTop (𝓝 η) → η = ν) :
    Tendsto μ atTop (𝓝 ν) := by
  by_contra h
  obtain ⟨U, hU, hfreq⟩ := not_tendsto_iff_exists_frequently_notMem.mp h
  obtain ⟨k, hk, havoid⟩ := extraction_of_frequently_atTop hfreq
  have hktight : IsTightMeasureSet (range fun n => ((μ ∘ k) n : Measure X)) :=
    htight.subset (range_comp_subset_range k (fun n => (μ n : Measure X)))
  obtain ⟨η, j, hj, hlim⟩ := exists_subseq_tendsto_of_tight (μ ∘ k) hktight
  have heq : η = ν := huniq η (k ∘ j) (hk.comp hj) hlim
  rw [heq] at hlim
  obtain ⟨n, hn⟩ := (hlim.eventually_mem hU).exists
  exact havoid (j n) hn

end KPZDirectedLandscape.FieldProbability
