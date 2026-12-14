module

public import KPZDirectedLandscape.FieldProbability.Holder.Seminorm
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Measure.Tight
import KPZDirectedLandscape.FieldProbability.Ascoli.HolderSets
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-!
# Tightness from anchor and Hölder moments

Markov's inequality controls the complement of the joint compact sublevel.
-/

public section

namespace KPZDirectedLandscape.FieldProbability

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

private theorem exists_holderThreshold (M : ℝ≥0) {ε : ℝ≥0∞}
    (hε : 0 < ε) (hεtop : ε ≠ ∞) :
    ∃ H : ℝ≥0, 0 < H ∧ (M : ℝ≥0∞) / H + (M : ℝ≥0∞) / H ≤ ε := by
  let e := ε.toNNReal
  have he : 0 < e := ENNReal.toNNReal_pos hε.ne' hεtop
  let H := (M + M) / e + 1
  have hH : 0 < H := by dsimp [H]; positivity
  have hbound : (M + M) / H ≤ e := by
    apply (div_le_iff₀ hH).mpr
    calc
      M + M = (M + M) / e * e := (div_mul_cancel₀ _ he.ne').symm
      _ ≤ H * e := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) he.le
      _ = e * H := mul_comm _ _
  refine ⟨H, hH, ?_⟩
  rw [← ENNReal.coe_div hH.ne', ← ENNReal.coe_add, ← ENNReal.coe_toNNReal hεtop,
    ENNReal.coe_le_coe, ← add_div]
  exact hbound

private theorem measure_holderStrictSuperlevel_le {X : Type*} [MeasurableSpace X]
    {ν : Measure X} {g : X → ℝ≥0∞} (hg : Measurable g) {H M : ℝ≥0} (hH : 0 < H)
    (hmoment : ∫⁻ f, g f ∂ν ≤ M) :
    ν {f | (H : ℝ≥0∞) < g f} ≤ (M : ℝ≥0∞) / H := by
  have hHne : (H : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.mpr hH.ne'
  calc
    ν {f | (H : ℝ≥0∞) < g f} ≤ ν {f | (H : ℝ≥0∞) ≤ g f} :=
      measure_mono fun f hf => (show (H : ℝ≥0∞) < g f from hf).le
    _ ≤ (∫⁻ f, g f ∂ν) / (H : ℝ≥0∞) :=
      meas_ge_le_lintegral_div hg.aemeasurable hHne ENNReal.coe_ne_top
    _ ≤ (M : ℝ≥0∞) / H := ENNReal.div_le_div_right hmoment _

/-- On a compact metric domain, an anchor bound and a moment bound for the Hölder
seminorm give tightness. -/
theorem isTightMeasureSet_of_anchor_holder_moments {K : Type*} [MetricSpace K]
    [CompactSpace K] (o : K) {ι : Type*} (μ : ι → ProbabilityMeasure C(K, ℝ))
    (p β : ℝ≥0) (hp : 0 < p) (hβ : 0 < β) (M : ℝ≥0)
    (hanchor : ∀ i, ∫⁻ f, ENNReal.ofReal (|f o| ^ (p : ℝ)) ∂(μ i : Measure C(K, ℝ)) ≤ M)
    (hholder : ∀ i, ∫⁻ f, holderSeminormPow p β f ∂(μ i : Measure C(K, ℝ)) ≤ M) :
    IsTightMeasureSet (range fun i => (μ i : Measure C(K, ℝ))) := by
  apply isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mpr
  intro ε hε
  by_cases hεtop : ε = ∞
  · exact ⟨∅, isCompact_empty, fun ν _ => hεtop ▸ le_top⟩
  obtain ⟨H, hH, hbound⟩ := exists_holderThreshold M hε hεtop
  let a := fun f : C(K, ℝ) => ENNReal.ofReal (|f o| ^ (p : ℝ))
  let b := holderSeminormPow (K := K) p β
  let S : Set C(K, ℝ) := {f | a f ≤ (H : ℝ≥0∞) ∧ b f ≤ (H : ℝ≥0∞)}
  refine ⟨S, isCompact_holderAnchorSublevel o p β H hp hβ, ?_⟩
  rintro _ ⟨i, rfl⟩
  have hcompl : Sᶜ = {f | (H : ℝ≥0∞) < a f} ∪ {f | (H : ℝ≥0∞) < b f} := by
    ext f
    change ¬ (a f ≤ (H : ℝ≥0∞) ∧ b f ≤ (H : ℝ≥0∞)) ↔
      (H : ℝ≥0∞) < a f ∨ (H : ℝ≥0∞) < b f
    rw [not_and_or, not_le, not_le]
  have ha := measure_holderStrictSuperlevel_le
    (continuous_holderAnchorPower o p).measurable hH (hanchor i)
  have hb := measure_holderStrictSuperlevel_le
    (measurable_holderSeminormPow p β) hH (hholder i)
  rw [hcompl]
  exact (measure_union_le _ _).trans ((add_le_add ha hb).trans hbound)

end KPZDirectedLandscape.FieldProbability
