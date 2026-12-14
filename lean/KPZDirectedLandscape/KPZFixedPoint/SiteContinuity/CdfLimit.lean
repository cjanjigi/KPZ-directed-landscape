module

public import KPZDirectedLandscape.KPZFixedPoint.SiteContinuity.CommonAnchor
import KPZDirectedLandscape.KPZFixedPoint.SiteContinuity.KernelLimit
import KPZDirectedLandscape.KPZFixedPoint.Domains.CommonEnvelope
import KPZDirectedLandscape.KPZFixedPoint.Domains.LiteralSeries
import KPZDirectedLandscape.Fredholm.Limit.Dominated

/-!
The common tagged envelope controls every sampled minor on the threshold
domain. Cutting the conjugated kernels to that domain preserves the Fredholm
series and gives the everywhere bound used by dominated convergence.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace KPZDirectedLandscape.KPZFixedPoint

open Fredholm

private noncomputable def siteCdfCut {m : ℕ} (b : Fin m → ℝ)
    (K : (Fin m × ℝ) → (Fin m × ℝ) → ℝ) (u v : Fin m × ℝ) : ℝ :=
  (thresholdSet b ×ˢ thresholdSet b).indicator (Function.uncurry K) (u, v)

private theorem siteCdfCut_minor {m : ℕ} (b : Fin m → ℝ)
    (K : (Fin m × ℝ) → (Fin m × ℝ) → ℝ) (k : ℕ) :
    minor (k := k) (siteCdfCut b K) =ᵐ[tupleMeasure (fredholmMeasure b) k] minor K := by
  let : SigmaFinite (fredholmMeasure b) := sigmaFinite_fredholmMeasure b
  have hs : ∀ᵐ u ∂fredholmMeasure b, u ∈ thresholdSet b :=
    ae_restrict_mem (measurableSet_thresholdSet b)
  have hc : ∀ᵐ z ∂tupleMeasure (fredholmMeasure b) k, ∀ i, z i ∈ thresholdSet b :=
    ae_all_iff.mpr fun i =>
      (Measure.quasiMeasurePreserving_eval (fun _ : Fin k => fredholmMeasure b) i).ae hs
  filter_upwards [hc] with z hz
  refine congrArg Matrix.det ?_
  ext i j
  exact indicator_of_mem (show (z i, z j) ∈ thresholdSet b ×ˢ thresholdSet b
    from ⟨hz i, hz j⟩) _

private theorem siteCdfCut_admissible {m : ℕ} (b : Fin m → ℝ)
    [SigmaFinite (fredholmMeasure b)] (K : Kernel ℝ (fredholmMeasure b)) :
    IsAdmissible (fredholmMeasure b) (siteCdfCut b K.val) := by
  constructor
  · intro k
    exact (K.property.integrable_minor k).congr (siteCdfCut_minor b K.val k).symm
  · refine K.property.summable_abs_integrals.congr (fun k => ?_)
    apply congrArg (fun z : ℝ => z / (k.factorial : ℝ))
    apply integral_congr_ae
    filter_upwards [siteCdfCut_minor b K.val k] with z hz
    exact congrArg norm hz.symm

private theorem siteCdfCut_det {m : ℕ} (b : Fin m → ℝ)
    [SigmaFinite (fredholmMeasure b)] (K : Kernel ℝ (fredholmMeasure b)) :
    detOneSub (⟨siteCdfCut b K.val, siteCdfCut_admissible b K⟩ : Kernel ℝ (fredholmMeasure b)) =
      detOneSub K := by
  apply tsum_congr
  intro k
  apply congrArg (fun z : ℝ => ((-1 : ℝ) ^ k / (k.factorial : ℝ)) * z)
  exact integral_congr_ae (siteCdfCut_minor b K.val k)

private theorem siteCdf_tendsto_of_neg {n m : ℕ}
    (x a : ℕ → Fin (n + 1) → ℝ) (x₀ a₀ : Fin (n + 1) → ℝ)
    (hx : ∀ k, StrictMono (x k)) (hx₀ : StrictMono x₀)
    (hn : ∀ k i, x k i < 0) (hn₀ : ∀ i, x₀ i < 0)
    (hcx : Tendsto x atTop (𝓝 x₀)) (hca : Tendsto a atTop (𝓝 a₀))
    (R M : ℝ) (hR : 0 ≤ R) (hb : ∀ k i, |x k i| ≤ R ∧ a k i ≤ M)
    (r : TASEP.Positive) (ξ b : Fin m → ℝ) (hξ : StrictMono ξ) :
    Tendsto (fun k => mqrCdf (indexedWedge (x k) (a k)) r ξ hξ b) atTop
      (𝓝 (mqrCdf (indexedWedge x₀ a₀) r ξ hξ b)) := by
  classical
  let : SigmaFinite (fredholmMeasure b) := sigmaFinite_fredholmMeasure b
  obtain ⟨d, A, C, hA, hC, hInt, hBound⟩ :=
    exists_mqrExtendedKernel_common_envelope (n + 1) R M r ξ b hξ
  let uncut (h : FiniteWedge) : Kernel ℝ (fredholmMeasure b) :=
    ⟨mqrExtendedKernel h r ξ hξ, isAdmissible_mqrExtendedKernel h r ξ hξ b⟩
  let conj (h : FiniteWedge) : Kernel ℝ (fredholmMeasure b) :=
    ⟨conjugate d (uncut h).val, (isAdmissible_conjugate_iff d _).mpr (uncut h).property⟩
  let cut (h : FiniteWedge) : Kernel ℝ (fredholmMeasure b) :=
    ⟨siteCdfCut b (conj h).val, siteCdfCut_admissible b (conj h)⟩
  have hdet (h : FiniteWedge) : detOneSub (cut h) = mqrCdf h r ξ hξ b :=
    (siteCdfCut_det b (conj h)).trans
      ((detOneSub_conjugate d (uncut h)).trans (mqrCdf_eq_detOneSub h r ξ hξ b).symm)
  simp_rw [← hdet]
  refine tendsto_detOneSub_of_bound (s := thresholdSet b) hA hC hInt ?_
    (ae_restrict_mem (measurableSet_thresholdSet b)) ?_
  · refine Eventually.of_forall fun k u v => ?_
    change ‖siteCdfCut b (conjugate d (mqrExtendedKernel (indexedWedge (x k) (a k))
      r ξ hξ)) u v‖ ≤ A u * C v
    unfold siteCdfCut
    by_cases h : (u, v) ∈ thresholdSet b ×ˢ thresholdSet b
    · rw [indicator_of_mem h]
      exact hBound _ ((indexedWedge_card_eq (hx k).injective).le)
        (indexedWedge_support_bounds _ _ (hx k) R M (hb k)) u v h.1 h.2
    · rw [indicator_of_notMem h, norm_zero]
      exact mul_nonneg (hA u) (hC v)
  · intro u hu v hv
    have hm : (u, v) ∈ thresholdSet b ×ˢ thresholdSet b := ⟨hu, hv⟩
    simp only [cut, conj, uncut, siteCdfCut, indicator_of_mem hm, Function.uncurry_apply_pair,
      conjugate]
    exact ((tendsto_indexedWedge_kernel_of_neg x a x₀ a₀ hx hx₀ hn hn₀ hcx hca R M hR hb
      r ξ hξ u v).const_mul (d u : ℝ)).mul_const ((d v)⁻¹ : ℝ)

theorem tendsto_mqrCdf_indexedWedge {n m : ℕ}
    (x a : ℕ → Fin (n + 1) → ℝ) (x₀ a₀ : Fin (n + 1) → ℝ)
    (hx : ∀ j, StrictMono (x j)) (hx₀ : StrictMono x₀)
    (hcx : Tendsto x atTop (𝓝 x₀)) (hca : Tendsto a atTop (𝓝 a₀))
    (r : TASEP.Positive) (ξ b : Fin m → ℝ) (hξ : StrictMono ξ) :
    Tendsto (fun j => mqrCdf (indexedWedge (x j) (a j)) r ξ hξ b) atTop
      (𝓝 (mqrCdf (indexedWedge x₀ a₀) r ξ hξ b)) := by
  obtain ⟨B, hB, hBx, hBx₀⟩ := indexedWedge_uniform_coordinates x x₀ hcx
  obtain ⟨M, _, hMa, _⟩ := indexedWedge_uniform_coordinates a a₀ hca
  let A := B + 1
  let y (k : ℕ) (i : Fin (n + 1)) := x k i - A
  let y₀ (i : Fin (n + 1)) := x₀ i - A
  have hy (k : ℕ) : StrictMono (y k) := fun _ _ h => sub_lt_sub_right (hx k h) A
  have hy₀ : StrictMono y₀ := fun _ _ h => sub_lt_sub_right (hx₀ h) A
  have hneg (k : ℕ) (i : Fin (n + 1)) : y k i < 0 := by
    dsimp [y, A]
    linarith only [(abs_le.mp (hBx k i)).2]
  have hneg₀ (i : Fin (n + 1)) : y₀ i < 0 := by
    dsimp [y₀, A]
    linarith only [(abs_le.mp (hBx₀ i)).2]
  have hcy : Tendsto y atTop (𝓝 y₀) := by
    apply tendsto_pi_nhds.mpr
    intro i
    exact ((continuous_apply i).continuousAt.tendsto.comp hcx).sub_const A
  have hb (k : ℕ) (i : Fin (n + 1)) : |y k i| ≤ B + A ∧ a k i ≤ M :=
    ⟨(abs_sub _ _).trans (add_le_add (hBx k i)
        (le_of_eq (abs_of_nonneg (by dsimp [A]; positivity)))),
      (le_abs_self _).trans (hMa k i)⟩
  simp_rw [indexedWedge_cdf_translate (x _) (a _) (hx _) A r ξ b hξ,
    indexedWedge_cdf_translate x₀ a₀ hx₀ A r ξ b hξ]
  exact siteCdf_tendsto_of_neg y a y₀ a₀ hy hy₀ hneg hneg₀ hcy hca (B + A) M
    (by dsimp [A]; positivity) hb r _ b _

end KPZDirectedLandscape.KPZFixedPoint
