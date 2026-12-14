module

public import KPZDirectedLandscape.FieldProbability.Holder.Seminorm
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import KPZDirectedLandscape.FieldProbability.Chain.PairMeasurable
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.MetricSpace.Sequences
import Mathlib.Topology.Order.Lattice

/-!
# Hölder moments of weak limits

Finite maxima along an exhaustion of the dense distinct pairs are continuous.
The open-set Portmanteau bound and monotone convergence give the moment bound
for their extended-valued supremum.
-/

public section

namespace KPZDirectedLandscape.FieldProbability

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

private theorem exists_holderSeminormPow_monotone_approx {K : Type*} [MetricSpace K]
    [CompactSpace K] (p β : ℝ≥0) :
    ∃ g : ℕ → C(K, ℝ) → ℝ≥0, (∀ n, Continuous (g n)) ∧ Monotone g ∧
      ∀ f, holderSeminormPow p β f = ⨆ n, (g n f : ℝ≥0∞) := by
  classical
  obtain ⟨D, hDc, hD⟩ := TopologicalSpace.exists_countable_dense K
  let P := {z : D × D // z.1 ≠ z.2}
  let countableDense : Countable D := hDc.to_subtype
  let countablePairs : Countable P := inferInstanceAs (Countable {z : D × D // z.1 ≠ z.2})
  obtain ⟨s, hsm, hs⟩ := exists_fieldFinsetExhaustion P
  let v (z : P) (f : C(K, ℝ)) : ℝ≥0 :=
    (dist (f z.1.1) (f z.1.2) ^ (p : ℝ) /
      dist (z.1.1 : K) z.1.2 ^ ((β : ℝ) * (p : ℝ))).toNNReal
  let g (n : ℕ) (f : C(K, ℝ)) := (s n).sup (fun z => v z f)
  refine ⟨g, ?_, ?_, ?_⟩
  · intro n
    exact Continuous.finset_sup_apply fun z _ =>
      continuous_real_toNNReal.comp (continuous_holderPairQuotient p β (z.1.1 : K) (z.1.2 : K))
  · intro m n hmn f
    exact Finset.sup_mono (hsm hmn)
  · intro f
    rw [holderSeminormPow_eq_iSup_dense hD p β]
    apply le_antisymm
    · refine iSup_le fun x => iSup_le fun y => iSup_le fun hxy => ?_
      let z : P := ⟨(x, y), hxy⟩
      obtain ⟨n, hn⟩ := hs z
      have hle : v z f ≤ g n f := Finset.le_sup (f := fun z => v z f) hn
      exact le_iSup_of_le n (ENNReal.coe_mono hle)
    · refine iSup_le fun n => ?_
      change (↑((s n).sup (fun z => v z f)) : ℝ≥0∞) ≤ _
      rw [Finset.apply_sup_eq_sup_comp_of_linearOrder _ ENNReal.coe_mono rfl]
      refine Finset.sup_le fun z _ => ?_
      exact le_iSup_of_le z.1.1
        (le_iSup_of_le z.1.2 (le_iSup_of_le z.2 le_rfl))

/-- A uniform Hölder moment bound passes to the weak limit. -/
theorem lintegral_holderSeminormPow_le_of_tendsto {K : Type*} [MetricSpace K]
    [CompactSpace K] {μ : ℕ → ProbabilityMeasure C(K, ℝ)} {ν : ProbabilityMeasure C(K, ℝ)}
    (hμ : Tendsto μ atTop (𝓝 ν)) (p β : ℝ≥0) {M : ℝ≥0}
    (hM : ∀ᶠ n in atTop, ∫⁻ f, holderSeminormPow p β f ∂(μ n : Measure C(K, ℝ)) ≤ M) :
    ∫⁻ f, holderSeminormPow p β f ∂(ν : Measure C(K, ℝ)) ≤ M := by
  obtain ⟨g, hgc, hgm, hg⟩ := exists_holderSeminormPow_monotone_approx (K := K) p β
  have hgc' (k : ℕ) : Continuous (fun f => (g k f : ℝ)) :=
    NNReal.continuous_coe.comp (hgc k)
  simp only [hg]
  rw [lintegral_iSup (f := fun n f => (g n f : ℝ≥0∞))
    (fun k => (ENNReal.continuous_coe.comp (hgc k)).measurable)
    (fun _ _ h f => ENNReal.coe_mono (hgm h f))]
  refine iSup_le fun k => ?_
  have hle (f : C(K, ℝ)) : (g k f : ℝ≥0∞) ≤ holderSeminormPow p β f := by
    rw [hg f]
    exact le_iSup (fun n => (g n f : ℝ≥0∞)) k
  have hlim := lintegral_le_liminf_lintegral_of_forall_isOpen_measure_le_liminf_measure
    (μ := (ν : Measure C(K, ℝ))) (μs := fun n => (μ n : Measure C(K, ℝ))) (hgc' k)
    (fun f => (g k f).coe_nonneg)
    (fun _ hG => ProbabilityMeasure.le_liminf_measure_open_of_tendsto hμ hG)
  simp only [ENNReal.ofReal_coe_nnreal] at hlim
  exact hlim.trans (liminf_le_of_frequently_le'
    (hM.mono (fun n hn => (lintegral_mono hle).trans hn)).frequently)

end KPZDirectedLandscape.FieldProbability
