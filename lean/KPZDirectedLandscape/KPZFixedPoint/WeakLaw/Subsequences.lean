module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Measure.Tight
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric

/-!
# Weak subsequences on finite real arrays

Prokhorov gives a compact closure of the laws. The Lévy–Prokhorov
metrization gives the first-countability needed to extract a subsequence.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace KPZDirectedLandscape.KPZFixedPoint

theorem weakLaw_subsequence {m : ℕ} (μ : ℕ → ProbabilityMeasure (Fin m → ℝ))
    (hμ : IsTightMeasureSet (range fun n => (μ n : Measure (Fin m → ℝ)))) :
    ∃ (ν : ProbabilityMeasure (Fin m → ℝ)) (k : ℕ → ℕ),
      StrictMono k ∧ Tendsto (μ ∘ k) atTop (𝓝 ν) := by
  have ht : IsTightMeasureSet {((ν : ProbabilityMeasure (Fin m → ℝ)) : Measure (Fin m → ℝ)) |
      ν ∈ range μ} := by
    convert hμ using 1
    ext ν
    constructor
    · rintro ⟨_, ⟨n, rfl⟩, rfl⟩
      exact ⟨n, rfl⟩
    · rintro ⟨n, rfl⟩
      exact ⟨μ n, mem_range_self n, rfl⟩
  have hc := isCompact_closure_of_isTightMeasureSet ht
  obtain ⟨ν, _, k, hk, hν⟩ := hc.isSeqCompact (fun n => subset_closure (mem_range_self n))
  exact ⟨ν, k, hk, hν⟩

end KPZDirectedLandscape.KPZFixedPoint
