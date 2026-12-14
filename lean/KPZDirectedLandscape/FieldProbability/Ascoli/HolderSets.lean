module

public import KPZDirectedLandscape.FieldProbability.Holder.Seminorm
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.MetricSpace.Equicontinuity
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.UniformSpace.Ascoli

/-!
# Compact sublevels for continuous fields

An anchor and an extended Hölder seminorm constrain a family of fields to a
common bounded range and give it a common modulus of continuity.
-/

public section

namespace KPZDirectedLandscape.FieldProbability

open Filter Set Topology
open scoped ENNReal NNReal UniformConvergence

/-- The anchor power is continuous in the compact-open topology. -/
theorem continuous_holderAnchorPower {K : Type*} [MetricSpace K] (o : K) (p : ℝ≥0) :
    Continuous (fun f : C(K, ℝ) => ENNReal.ofReal (|f o| ^ (p : ℝ))) :=
  ENNReal.continuous_ofReal.comp
    ((continuous_eval_const o).abs.rpow_const (fun _ => Or.inr p.coe_nonneg))

private theorem dist_le_of_holderSeminormPow_le {K : Type*} [MetricSpace K]
    {p β H : ℝ≥0} (hp : 0 < (p : ℝ)) {f : C(K, ℝ)}
    (hf : holderSeminormPow p β f ≤ (H : ℝ≥0∞)) (x y : K) :
    dist (f x) (f y) ≤ (H : ℝ) ^ (p : ℝ)⁻¹ * dist x y ^ (β : ℝ) := by
  by_cases hxy : x = y
  · subst y
    rw [dist_self]
    exact mul_nonneg (Real.rpow_nonneg H.coe_nonneg _) (Real.rpow_nonneg dist_nonneg _)
  have hpair : ENNReal.ofReal
      (dist (f x) (f y) ^ (p : ℝ) / dist x y ^ ((β : ℝ) * (p : ℝ))) ≤ (H : ℝ≥0∞) := by
    exact (le_iSup_of_le x
      (le_iSup_of_le y (le_iSup_of_le hxy le_rfl)) :
        _ ≤ holderSeminormPow p β f).trans hf
  have hquot : dist (f x) (f y) ^ (p : ℝ) / dist x y ^ ((β : ℝ) * (p : ℝ)) ≤
      (H : ℝ) := (ENNReal.ofReal_le_iff_le_toReal ENNReal.coe_ne_top).mp hpair
  have hpow := (div_le_iff₀ (Real.rpow_pos_of_pos (dist_pos.mpr hxy) _)).mp hquot
  apply (Real.rpow_le_rpow_iff dist_nonneg (by positivity) hp).mp
  rwa [Real.mul_rpow (Real.rpow_nonneg H.coe_nonneg _) (Real.rpow_nonneg dist_nonneg _),
    Real.rpow_inv_rpow H.coe_nonneg hp.ne', ← Real.rpow_mul dist_nonneg]

private theorem equicontinuous_of_holderSeminormPow_le {K : Type*} [MetricSpace K]
    {p β H : ℝ≥0} (hp : 0 < (p : ℝ)) (hβ : 0 < (β : ℝ)) {S : Set C(K, ℝ)}
    (hS : ∀ f ∈ S, holderSeminormPow p β f ≤ (H : ℝ≥0∞)) :
    Equicontinuous (fun (f : S) (x : K) => f.val x) := by
  intro x
  rw [Metric.equicontinuousAt_iff_right]
  intro ε hε
  have hmodulus : Continuous (fun y : K =>
      (H : ℝ) ^ (p : ℝ)⁻¹ * dist x y ^ (β : ℝ)) :=
    continuous_const.mul
      ((continuous_const.dist continuous_id).rpow_const (fun _ => Or.inr hβ.le))
  have hsmall : ∀ᶠ y in 𝓝 x, (H : ℝ) ^ (p : ℝ)⁻¹ * dist x y ^ (β : ℝ) < ε := by
    apply hmodulus.continuousAt.eventually_lt continuousAt_const
    simpa [Real.zero_rpow hβ.ne'] using hε
  filter_upwards [hsmall] with y hy f
  exact (dist_le_of_holderSeminormPow_le hp (hS f.val f.property) x y).trans_lt hy

private theorem abs_eval_le_of_holder_bounds {K : Type*} [MetricSpace K] [CompactSpace K]
    {p β H : ℝ≥0} (hp : 0 < (p : ℝ)) {o : K} {f : C(K, ℝ)}
    (ha : ENNReal.ofReal (|f o| ^ (p : ℝ)) ≤ (H : ℝ≥0∞))
    (hf : holderSeminormPow p β f ≤ (H : ℝ≥0∞)) (x : K) :
    |f x| ≤ (H : ℝ) ^ (p : ℝ)⁻¹ +
      (H : ℝ) ^ (p : ℝ)⁻¹ * Metric.diam (univ : Set K) ^ (β : ℝ) := by
  have ho : |f o| ≤ (H : ℝ) ^ (p : ℝ)⁻¹ := by
    apply (Real.rpow_le_rpow_iff (abs_nonneg _) (Real.rpow_nonneg H.coe_nonneg _) hp).mp
    rw [Real.rpow_inv_rpow H.coe_nonneg hp.ne']
    exact (ENNReal.ofReal_le_iff_le_toReal ENNReal.coe_ne_top).mp ha
  have hd : dist x o ≤ Metric.diam (univ : Set K) :=
    Metric.dist_le_diam_of_mem isCompact_univ.isBounded (mem_univ _) (mem_univ _)
  have hdiff : dist (f x) (f o) ≤
      (H : ℝ) ^ (p : ℝ)⁻¹ * Metric.diam (univ : Set K) ^ (β : ℝ) :=
    (dist_le_of_holderSeminormPow_le hp hf x o).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow dist_nonneg hd β.coe_nonneg)
        (Real.rpow_nonneg H.coe_nonneg _))
  calc
    |f x| = dist (f x) 0 := by rw [Real.dist_eq, sub_zero]
    _ ≤ dist (f x) (f o) + dist (f o) 0 := dist_triangle _ _ _
    _ ≤ _ := by
      rw [Real.dist_eq (f o) 0, sub_zero, add_comm]
      exact add_le_add ho hdiff

/-- Joint finite sublevels of the anchor power and Hölder seminorm power are compact. -/
theorem isCompact_holderAnchorSublevel {K : Type*} [MetricSpace K] [CompactSpace K]
    (o : K) (p β H : ℝ≥0) (hp : 0 < p) (hβ : 0 < β) :
    IsCompact {f : C(K, ℝ) | ENNReal.ofReal (|f o| ^ (p : ℝ)) ≤ (H : ℝ≥0∞) ∧
      holderSeminormPow p β f ≤ (H : ℝ≥0∞)} := by
  let S : Set C(K, ℝ) :=
    {f | ENNReal.ofReal (|f o| ^ (p : ℝ)) ≤ (H : ℝ≥0∞) ∧
      holderSeminormPow p β f ≤ (H : ℝ≥0∞)}
  have hclosed : IsClosed S :=
    ((continuous_holderAnchorPower o p).lowerSemicontinuous.isClosed_preimage _).inter
      ((lowerSemicontinuous_holderSeminormPow (K := K) p β).isClosed_preimage _)
  have heq : Equicontinuous (fun (f : S) (x : K) => f.val x) :=
    equicontinuous_of_holderSeminormPow_le (NNReal.coe_pos.mpr hp) (NNReal.coe_pos.mpr hβ)
      (fun _ hf => hf.2)
  let : T2Space (K →ᵤ[{A | IsCompact A}] ℝ) :=
    UniformOnFun.t2Space_of_covering
      (eq_univ_iff_forall.mpr fun x => mem_sUnion_of_mem (mem_singleton x) isCompact_singleton)
  have hemb :
      IsClosedEmbedding (ContinuousMap.toUniformOnFunIsCompact :
        C(K, ℝ) → K →ᵤ[{A | IsCompact A}] ℝ) :=
    ⟨ContinuousMap.isUniformEmbedding_toUniformOnFunIsCompact.isEmbedding,
      ContinuousMap.isUniformEmbedding_toUniformOnFunIsCompact.isUniformInducing
        |>.isComplete_range.isClosed⟩
  let R := (H : ℝ) ^ (p : ℝ)⁻¹ + (H : ℝ) ^ (p : ℝ)⁻¹ * Metric.diam (univ : Set K) ^ (β : ℝ)
  change IsCompact S
  rw [← hclosed.closure_eq]
  refine ArzelaAscoli.isCompact_closure_of_isClosedEmbedding
    (F := fun (f : C(K, ℝ)) (x : K) => f x) (𝔖 := {A | IsCompact A})
    (fun _ hA => hA) hemb (fun A _ => heq.equicontinuousOn A) ?_
  intro _ _ x _
  refine ⟨Icc (-R) R, isCompact_Icc, fun f hf => abs_le.mp ?_⟩
  exact abs_eval_le_of_holder_bounds (NNReal.coe_pos.mpr hp) hf.1 hf.2 x

end KPZDirectedLandscape.FieldProbability
