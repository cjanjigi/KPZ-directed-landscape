-- Adapted from cjanjigi/KPZ (Chris Janjigian), PathLaws/Brownian/ProductStrongMarkov.lean at commit 83ea996.
module

import all KPZDirectedLandscape.Brownian.Stop.Deterministic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Basic.NNReal.Basic

/-! Dyadic ceilings preserve raw stopping, and the shifted law factors on each stopped event. -/

public section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace KPZDirectedLandscape.Brownian

private noncomputable def brownianDyadicGrid (n k : ℕ) : ℝ≥0 :=
  (k : ℝ≥0) / 2 ^ n

private noncomputable def brownianDyadicCeil (n : ℕ) (s : ℝ≥0) : ℝ≥0 :=
  brownianDyadicGrid n ⌈s * (2 : ℝ≥0) ^ n⌉₊

private theorem le_brownianDyadicCeil (n : ℕ) (s : ℝ≥0) :
    s ≤ brownianDyadicCeil n s := by
  rw [brownianDyadicCeil, brownianDyadicGrid, le_div_iff₀ (by positivity)]
  exact Nat.le_ceil _

private theorem brownianDyadicCeil_le_iff (n : ℕ) (s t : ℝ≥0) :
    brownianDyadicCeil n s ≤ t ↔ s ≤ brownianDyadicGrid n ⌊t * (2 : ℝ≥0) ^ n⌋₊ := by
  have hp : (0 : ℝ≥0) < 2 ^ n := by positivity
  rw [brownianDyadicCeil, brownianDyadicGrid, brownianDyadicGrid, div_le_iff₀ hp,
    ← Nat.le_floor_iff (zero_le : 0 ≤ t * 2 ^ n), Nat.ceil_le, le_div_iff₀ hp]

private theorem isStoppingTime_brownianDyadicCeil {τ : C(ℝ≥0, ℝ) → ℝ≥0}
    (hτ : IsStoppingTime brownianNaturalFiltration (fun f => (τ f : WithTop ℝ≥0))) (n : ℕ) :
    IsStoppingTime brownianNaturalFiltration (fun f => (brownianDyadicCeil n (τ f) : WithTop ℝ≥0)) := by
  intro t
  let q := brownianDyadicGrid n ⌊t * (2 : ℝ≥0) ^ n⌋₊
  have hqt : q ≤ t := (div_le_iff₀ (by positivity : (0 : ℝ≥0) < 2 ^ n)).2 (Nat.floor_le zero_le)
  have he : {f | (brownianDyadicCeil n (τ f) : WithTop ℝ≥0) ≤ t} =
      {f | (τ f : WithTop ℝ≥0) ≤ q} := by
    ext f
    simp only [mem_ofPred_eq, WithTop.coe_le_coe, brownianDyadicCeil_le_iff, q]
  rw [he]
  exact brownianNaturalFiltration.mono hqt _ (hτ q)

private theorem tendsto_brownianDyadicCeil (s : ℝ≥0) :
    Tendsto (fun n => brownianDyadicCeil n s) atTop (𝓝 s) := by
  apply tendsto_iff_dist_tendsto_zero.2
  have hlim : Tendsto (fun n : ℕ => ((2 : ℝ) ^ n)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
  refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) hlim
  have hp : (0 : ℝ≥0) < 2 ^ n := by positivity
  have hupper : brownianDyadicCeil n s ≤ s + 1 / 2 ^ n := by
    calc
      brownianDyadicCeil n s ≤ (s * 2 ^ n + 1) / 2 ^ n := by
        rw [brownianDyadicCeil, brownianDyadicGrid, div_le_div_iff_of_pos_right hp]
        refine (Nat.cast_le.2 (Nat.ceil_le_floor_add_one _)).trans ?_
        push_cast
        exact add_le_add_left (Nat.floor_le (show 0 ≤ s * 2 ^ n from zero_le)) 1
      _ = s + 1 / 2 ^ n := by rw [add_div, mul_div_cancel_right₀ _ hp.ne']
  rw [NNReal.dist_eq, abs_of_nonneg (sub_nonneg.2 (NNReal.coe_le_coe.2 (le_brownianDyadicCeil n s)))]
  have hh := NNReal.coe_le_coe.2 hupper
  push_cast at hh
  linarith only [hh, one_div ((2 : ℝ) ^ n)]

private theorem map_restrict_postStopIncrementPath_dyadic {W : ProbabilityMeasure C(ℝ≥0, ℝ)}
    (hW : IsBrownianReal (fun t f => f t) (W : Measure C(ℝ≥0, ℝ)))
    {τ : C(ℝ≥0, ℝ) → ℝ≥0}
    (hτ : IsStoppingTime brownianNaturalFiltration (fun f => (τ f : WithTop ℝ≥0)))
    (T : ℝ≥0) (hbound : ∀ f, τ f ≤ T) (n : ℕ)
    {A : Set C(ℝ≥0, ℝ)} (hA : MeasurableSet[hτ.measurableSpace] A) :
    ((W : Measure C(ℝ≥0, ℝ)).restrict A).map (postStopIncrementPath (fun f =>
      brownianDyadicCeil n (τ f))) = (W : Measure C(ℝ≥0, ℝ)) A • (W : Measure C(ℝ≥0, ℝ)) := by
  let μ : Measure C(ℝ≥0, ℝ) := W
  let σ : C(ℝ≥0, ℝ) → ℝ≥0 := fun f => brownianDyadicCeil n (τ f)
  have hσ := isStoppingTime_brownianDyadicCeil hτ n
  have hAσ := hτ.measurableSpace_mono hσ
    (fun f => WithTop.coe_le_coe.2 (le_brownianDyadicCeil n (τ f))) A hA
  have hAm : MeasurableSet A := hτ.measurableSpace_le A hA
  let I := Fin (⌈T * (2 : ℝ≥0) ^ n⌉₊ + 1)
  let k : C(ℝ≥0, ℝ) → I := fun f =>
    ⟨⌈τ f * (2 : ℝ≥0) ^ n⌉₊, Nat.lt_succ_of_le (Nat.ceil_mono (mul_le_mul_of_nonneg_right (hbound f) zero_le))⟩
  let r : I → ℝ≥0 := fun i => brownianDyadicGrid n i
  have hσr (f) : σ f = r (k f) := rfl
  have hr : Injective r := by
    intro i j hij
    apply Fin.ext
    apply Nat.cast_injective (R := ℝ≥0)
    exact (div_left_inj' (by positivity : (2 : ℝ≥0) ^ n ≠ 0)).mp hij
  let E : I → Set C(ℝ≥0, ℝ) := fun i => A ∩ {f | σ f = r i}
  have hE (i : I) : MeasurableSet[brownianNaturalFiltration (r i)] (E i) := by
    have he : E i = A ∩ {f | (σ f : WithTop ℝ≥0) = r i} := by
      ext f
      simp only [E, mem_inter_iff, mem_ofPred_eq, WithTop.coe_inj]
    rw [he, ← hσ.measurableSet_inter_eq_iff]
    exact hAσ.inter ((hσ.measurable) (measurableSet_singleton _))
  have hEm (i : I) : MeasurableSet (E i) := brownianNaturalFiltration.le _ _ (hE i)
  have hdis : Pairwise (Disjoint on E) := by
    intro i j hij
    refine disjoint_left.2 fun f hf hg => hij (hr ?_)
    exact hf.2.symm.trans hg.2
  have hcover : (⋃ i, E i) = A := by
    ext f
    exact mem_iUnion.trans ⟨fun ⟨_, hf⟩ => hf.1, fun hf => ⟨k f, hf, hσr f⟩⟩
  refine Measure.ext fun B hB => ?_
  let F := postStopIncrementPath σ ⁻¹' B
  have hF : MeasurableSet F := hB.preimage (measurable_postStopIncrementPath hσ)
  have hi (i : I) : μ (E i ∩ F) = μ (E i) * μ B := by
    let shift := postStopIncrementPath (fun _ => r i)
    have hchange : E i ∩ F = E i ∩ (shift ⁻¹' B) := by
      ext f
      refine and_congr_right fun hf => ?_
      change postStopIncrementPath σ f ∈ B ↔ shift f ∈ B
      have hh : postStopIncrementPath σ f = shift f := by
        ext t
        change f (σ f + t) - f (σ f) = f (r i + t) - f (r i)
        rw [hf.2]
      rw [hh]
    have hLaw := postStopIncrementPath_const_law hW (r i)
    have hmap : μ (shift ⁻¹' B) = μ B := by
      rw [← Measure.map_apply_of_aemeasurable hLaw.aemeasurable hB, hLaw.map_eq]
    rw [hchange, (Indep_iff _ _ _).1 (postStopIncrementPath_const_indep hW (r i))
      _ _ (hE i) ⟨B, hB, rfl⟩, hmap]
  change ((μ.restrict A).map (postStopIncrementPath σ)) B = (μ A • μ) B
  rw [Measure.map_apply (measurable_postStopIncrementPath hσ) hB,
    Measure.restrict_apply hF, inter_comm, ← hcover, iUnion_inter,
    measure_iUnion (fun i j hij => (hdis hij).mono inter_subset_left inter_subset_left)
      (fun i => (hEm i).inter hF),
    Measure.smul_apply, smul_eq_mul, measure_iUnion hdis hEm]
  simp only [hi, ENNReal.tsum_mul_right]

end KPZDirectedLandscape.Brownian
