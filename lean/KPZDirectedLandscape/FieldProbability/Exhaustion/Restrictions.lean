module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Measure.Tight
public import Mathlib.Topology.Compactness.SigmaCompact
import Mathlib.Analysis.SpecificLimits.Basic
import KPZDirectedLandscape.FieldProbability.Exhaustion.Compatible

/-! Compact-open tightness follows from tightness on every window of a compact
exhaustion. The complement of the global compact set is the union of the
preimages of the window complements. -/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace KPZDirectedLandscape.FieldProbability

private theorem tsum_exhaustion_half_powers :
    (∑' j : ℕ, ((2 : ℝ≥0∞)⁻¹) ^ (j + 1)) = 1 := by
  rw [ENNReal.tsum_geometric_add_one, ENNReal.one_sub_inv_two, inv_inv]
  exact ENNReal.inv_mul_cancel (by norm_num) (by simp)

private theorem restrict_exhaustion_compl_eq_iUnion {X : Type*} [TopologicalSpace X]
    (K : CompactExhaustion X) (G : ∀ j, Set C(K j, ℝ)) :
    {f : C(X, ℝ) | ∀ j, f.restrict (K j) ∈ G j}ᶜ =
      ⋃ j, (fun f : C(X, ℝ) => f.restrict (K j)) ⁻¹' (G j)ᶜ := by
  classical
  ext f
  simp only [mem_compl_iff, mem_ofPred_eq, not_forall, mem_iUnion, mem_preimage]

private theorem restrict_exhaustion_measure_preimage {X : Type*} [TopologicalSpace X]
    (K : CompactExhaustion X) (μ : ProbabilityMeasure C(X, ℝ)) (j : ℕ)
    (G : Set C(K j, ℝ)) (hG : IsCompact G) :
    (μ : Measure C(X, ℝ)) ((fun f : C(X, ℝ) => f.restrict (K j)) ⁻¹' Gᶜ) =
      (μ.map (fun f => f.restrict (K j)) : Measure C(K j, ℝ)) Gᶜ := by
  rw [ProbabilityMeasure.toMeasure_map,
    Measure.map_apply (ContinuousMap.continuous_restrict (K j)).measurable
      hG.isClosed.measurableSet.compl]

/-- Tightness on each member of a compact exhaustion implies compact-open tightness. -/
theorem isTightMeasureSet_of_restrict_exhaustion {X : Type*} [TopologicalSpace X]
    [T2Space X] (K : CompactExhaustion X) (S : Set (ProbabilityMeasure C(X, ℝ)))
    (hK : ∀ j, IsTightMeasureSet ((fun μ : ProbabilityMeasure C(X, ℝ) =>
      (μ.map (fun f => f.restrict (K j)) : Measure C(K j, ℝ))) '' S)) :
    IsTightMeasureSet ((fun μ : ProbabilityMeasure C(X, ℝ) => (μ : Measure C(X, ℝ))) '' S) := by
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  intro ε hε
  -- Capping at one also gives a finite budget when ε is infinite.
  let δ : ℝ≥0∞ := min ε 1
  have hδ : 0 < δ := lt_min hε zero_lt_one
  let budget (j : ℕ) : ℝ≥0∞ := δ * ((2 : ℝ≥0∞)⁻¹) ^ (j + 1)
  have hbudget (j : ℕ) : 0 < budget j := by
    change 0 < δ * ((2 : ℝ≥0∞)⁻¹) ^ (j + 1)
    exact pos_iff_ne_zero.mpr (mul_ne_zero hδ.ne' (pow_ne_zero _ (by simp)))
  have hsum : ∑' j, budget j = δ := by
    simp only [budget, ENNReal.tsum_mul_left, tsum_exhaustion_half_powers, mul_one]
  have hwindow (j : ℕ) :
      ∃ G : Set C(K j, ℝ), IsCompact G ∧ ∀ μ ∈ S,
        (μ.map (fun f => f.restrict (K j)) : Measure C(K j, ℝ)) Gᶜ ≤ budget j := by
    obtain ⟨G, hG, hmass⟩ :=
      isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp (hK j) _ (hbudget j)
    exact ⟨G, hG, fun μ hμ => hmass _ (mem_image_of_mem _ hμ)⟩
  choose G hG hmass using hwindow
  refine ⟨{f | ∀ j, f.restrict (K j) ∈ G j}, isCompact_setOf_restrict_exhaustion_mem K G hG, ?_⟩
  rintro _ ⟨μ, hμ, rfl⟩
  rw [restrict_exhaustion_compl_eq_iUnion K G]
  calc
    (μ : Measure C(X, ℝ)) (⋃ j, (fun f : C(X, ℝ) => f.restrict (K j)) ⁻¹' (G j)ᶜ) ≤
        ∑' j, (μ : Measure C(X, ℝ)) ((fun f : C(X, ℝ) => f.restrict (K j)) ⁻¹' (G j)ᶜ) :=
      measure_iUnion_le _
    _ ≤ ∑' j, budget j := ENNReal.tsum_le_tsum fun j => by
      rw [restrict_exhaustion_measure_preimage K μ j (G j) (hG j)]
      exact hmass j μ hμ
    _ = δ := hsum
    _ ≤ ε := min_le_left _ _

end KPZDirectedLandscape.FieldProbability
