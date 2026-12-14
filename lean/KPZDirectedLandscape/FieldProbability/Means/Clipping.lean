module

public import KPZDirectedLandscape.FieldProbability.Means.Tails
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-! # Clipped observables and integrability of the weak limit

Bounded continuous absolute clips transfer the first-moment bound to the limit law.
Signed clips will then transfer the expectations.
-/

public section

open Filter MeasureTheory
open scoped BoundedContinuousFunction ENNReal Topology

namespace KPZDirectedLandscape.FieldProbability

variable {X : Type*} [TopologicalSpace X]

private def absClip (g : C(X, ℝ)) (m : ℕ) : X →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfBound
    ⟨fun x => min |g x| (m : ℝ), g.continuous.abs.min continuous_const⟩ m (by
      intro x y
      change dist (min |g x| (m : ℝ)) (min |g y| (m : ℝ)) ≤ _
      rw [Real.dist_eq, abs_le]
      have hnonneg (z : X) : 0 ≤ min |g z| (m : ℝ) :=
        le_min (abs_nonneg _) (Nat.cast_nonneg _)
      constructor
      · linarith only [hnonneg x, min_le_right |g y| (m : ℝ)]
      · exact (sub_le_self _ (hnonneg y)).trans (min_le_right _ _))

/-- The continuous observable clipped to the interval from `-m` to `m`. -/
@[expose] def meansSignedClip (g : C(X, ℝ)) (m : ℕ) : X →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfBound
    ⟨fun x => max (-(m : ℝ)) (min (m : ℝ) (g x)),
      continuous_const.max (continuous_const.min g.continuous)⟩ (2 * (m : ℝ)) (by
      intro x y
      change dist (max (-(m : ℝ)) (min (m : ℝ) (g x)))
        (max (-(m : ℝ)) (min (m : ℝ) (g y))) ≤ _
      rw [Real.dist_eq, abs_le]
      have hlo (z : X) : -(m : ℝ) ≤ max (-(m : ℝ)) (min (m : ℝ) (g z)) := le_max_left _ _
      have hhi (z : X) : max (-(m : ℝ)) (min (m : ℝ) (g z)) ≤ m :=
        max_le ((neg_nonpos.mpr (Nat.cast_nonneg m)).trans (Nat.cast_nonneg m))
          (min_le_left _ _)
      constructor
      · linarith only [hlo x, hhi y]
      · linarith only [hlo y, hhi x])

private theorem absClip_nonneg (g : C(X, ℝ)) (m : ℕ) (x : X) : 0 ≤ absClip g m x :=
  le_min (abs_nonneg _) (Nat.cast_nonneg _)

variable [MeasurableSpace X] [BorelSpace X]

private theorem lintegral_abs_lt_top_imp_integrable (g : C(X, ℝ)) {η : Measure X}
    (h : ∫⁻ x, ENNReal.ofReal |g x| ∂η < ⊤) : Integrable g η := by
  refine ⟨g.continuous.measurable.aestronglyMeasurable, (hasFiniteIntegral_iff_norm g).2 ?_⟩
  simpa only [Real.norm_eq_abs] using h

private theorem absClip_integrable (g : C(X, ℝ)) (m : ℕ) (η : ProbabilityMeasure X) :
    Integrable (absClip g m) (η : Measure X) := by
  refine (integrable_const (μ := (η : Measure X)) (m : ℝ)).mono' (absClip g m).continuous.measurable.aestronglyMeasurable
    (Eventually.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (absClip_nonneg g m x)]
  exact min_le_right _ _

private theorem limit_lintegral_abs_le {μ : ℕ → ProbabilityMeasure X} {ν : ProbabilityMeasure X}
    (hμ : Tendsto μ atTop (𝓝 ν)) (g : C(X, ℝ)) {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ n, ∫⁻ x, ENNReal.ofReal |g x| ∂(μ n : Measure X) ≤ ENNReal.ofReal B) :
    ∫⁻ x, ENNReal.ofReal |g x| ∂(ν : Measure X) ≤ ENNReal.ofReal B := by
  have hclip (m : ℕ) :
      ∫⁻ x, ENNReal.ofReal (absClip g m x) ∂(ν : Measure X) ≤ ENNReal.ofReal B := by
    have htest := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hμ (absClip g m)
    have hbound : ∫ x, absClip g m x ∂(ν : Measure X) ≤ B := by
      refine le_of_tendsto' htest fun n => ?_
      have hn : ∫⁻ x, ENNReal.ofReal (absClip g m x) ∂(μ n : Measure X) ≤ ENNReal.ofReal B :=
        (lintegral_mono fun _ => ENNReal.ofReal_le_ofReal (min_le_left _ _)).trans (hB n)
      rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall (absClip_nonneg g m))
        (absClip_integrable g m (μ n)).aestronglyMeasurable]
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hn).trans_eq (ENNReal.toReal_ofReal hB0)
    rw [← ofReal_integral_eq_lintegral_ofReal (absClip_integrable g m ν)
      (Eventually.of_forall (absClip_nonneg g m))]
    exact ENNReal.ofReal_le_ofReal hbound
  have hsup (x : X) : ENNReal.ofReal |g x| = ⨆ m : ℕ, ENNReal.ofReal (absClip g m x) := by
    obtain ⟨m, hm⟩ := exists_nat_ge |g x|
    refine le_antisymm (le_iSup_of_le m ?_) (iSup_le fun n => ?_)
    · change ENNReal.ofReal |g x| ≤ ENNReal.ofReal (min |g x| (m : ℝ))
      rw [min_eq_left hm]
    · exact ENNReal.ofReal_le_ofReal (min_le_left _ _)
  simp_rw [hsup]
  rw [lintegral_iSup]
  · exact iSup_le hclip
  · intro m
    exact ENNReal.measurable_ofReal.comp (absClip g m).continuous.measurable
  · intro m n hmn x
    exact ENNReal.ofReal_le_ofReal (min_le_min_left _ (Nat.cast_le.mpr hmn))

/-- A uniformly integrable continuous observable is integrable under every input law
and under its weak limit. -/
theorem means_integrable_of_tendsto {μ : ℕ → ProbabilityMeasure X} {ν : ProbabilityMeasure X}
    (hμ : Tendsto μ atTop (𝓝 ν)) (g : C(X, ℝ)) (hui : UniformlyIntegrableLaws μ g) :
    (∀ n, Integrable g (μ n : Measure X)) ∧ Integrable g (ν : Measure X) := by
  obtain ⟨B, hB0, hB⟩ := hui.exists_lintegral_abs_le
  refine ⟨fun n => lintegral_abs_lt_top_imp_integrable g ((hB n).trans_lt ENNReal.ofReal_lt_top),
    lintegral_abs_lt_top_imp_integrable g
      ((limit_lintegral_abs_le hμ g hB0 hB).trans_lt ENNReal.ofReal_lt_top)⟩

end KPZDirectedLandscape.FieldProbability
