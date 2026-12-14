module

public import KPZDirectedLandscape.KPZFixedPoint.SiteContinuity.IndexedWedge
public import KPZDirectedLandscape.KPZFixedPoint.Recenter.Translation
import Mathlib.Analysis.Normed.Group.Bounded

/-! A common strict right anchor for a convergent sequence of ordered wedges. -/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace KPZDirectedLandscape.KPZFixedPoint

private theorem indexedWedge_translate {n : ℕ} (x a : Fin (n + 1) → ℝ)
    (hx : StrictMono x) (A : ℝ) :
    rescaleWedge ⟨1, zero_lt_one⟩ A 0 (indexedWedge x a) =
      indexedWedge (fun i => x i - A) a := by
  classical
  let h := rescaleWedge ⟨1, zero_lt_one⟩ A 0 (indexedWedge x a)
  let g := indexedWedge (fun i => x i - A) a
  have hs : h.sites = g.sites := by
    change (rescaleWedge ⟨1, zero_lt_one⟩ A 0 (indexedWedge x a)).sites = _
    rw [rescaleWedge_one_sites]
    change (Finset.univ.image x).image (fun y => y - A) = _
    exact Finset.image_image
  have hg (y : h.sites) : h.height y = g.height ⟨y.val, hs ▸ y.property⟩ := by
    have hmono : StrictMono (fun i => x i - A) :=
      fun _ _ hij => sub_lt_sub_right (hx hij) A
    obtain ⟨i, hi⟩ := (indexedWedgeEquiv (a := a) hmono.injective).surjective
      ⟨y.val, hs ▸ y.property⟩
    have hy : x i - A = y.val := congrArg Subtype.val hi
    have e : y = ⟨x i - A, hy ▸ y.property⟩ := Subtype.ext hy.symm
    rw [show g.height ⟨y.val, hs ▸ y.property⟩ = a i from
      hi ▸ indexedWedge_height_equiv (a := a) hmono.injective i]
    rw [e]
    exact (rescaleWedge_one_height A (indexedWedge x a) (indexedWedgeEquiv hx.injective i) _).trans
      (indexedWedge_height_equiv hx.injective i)
  change h = g
  generalize h = H at hs hg ⊢
  generalize g = G at hs hg ⊢
  cases H
  cases G
  cases hs
  congr
  exact funext hg

theorem indexedWedge_cdf_translate {n m : ℕ} (x a : Fin (n + 1) → ℝ)
    (hx : StrictMono x) (A : ℝ) (r : TASEP.Positive) (ξ b : Fin m → ℝ)
    (hξ : StrictMono ξ) :
    mqrCdf (indexedWedge x a) r ξ hξ b =
      mqrCdf (indexedWedge (fun i => x i - A) a) r (fun i => ξ i - A)
        (fun _ _ hij => sub_lt_sub_right (hξ hij) A) b := by
  rw [mqrCdf_translate (indexedWedge x a) r A ξ hξ b, indexedWedge_translate x a hx A]

/-- A single bound on every coordinate of the sequence and its limit. -/
theorem indexedWedge_uniform_coordinates {n : ℕ}
    (x : ℕ → Fin (n + 1) → ℝ) (x₀ : Fin (n + 1) → ℝ)
    (hc : Tendsto x atTop (𝓝 x₀)) :
    ∃ B : ℝ, 0 ≤ B ∧ (∀ j i, |x j i| ≤ B) ∧ ∀ i, |x₀ i| ≤ B := by
  obtain ⟨C, hC⟩ := (Metric.isBounded_range_of_tendsto x hc).exists_norm_le
  refine ⟨max C ‖x₀‖, (norm_nonneg _).trans (le_max_right _ _), ?_, ?_⟩
  · intro j i
    rw [← Real.norm_eq_abs]
    exact (norm_le_pi_norm (x j) i).trans ((hC _ ⟨j, rfl⟩).trans (le_max_left _ _))
  · intro i
    rw [← Real.norm_eq_abs]
    exact (norm_le_pi_norm x₀ i).trans (le_max_right _ _)

theorem indexedWedge_support_bounds {n : ℕ} (x a : Fin (n + 1) → ℝ)
    (hx : StrictMono x) (R M : ℝ) (hb : ∀ i, |x i| ≤ R ∧ a i ≤ M) :
    ∀ y : (indexedWedge x a).sites, |y.val| ≤ R ∧ (indexedWedge x a).height y ≤ M := by
  intro y
  obtain ⟨i, rfl⟩ := (indexedWedgeEquiv (a := a) hx.injective).surjective y
  simpa only [indexedWedgeEquiv_val, indexedWedge_height_equiv] using hb i

end KPZDirectedLandscape.KPZFixedPoint
