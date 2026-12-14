module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Measure.Tight
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Order.Interval.Set.Pi

/-!
# Tightness from proper coordinate limits

At sufficiently late indices the complement of a compact box is bounded by the
sum of coordinate tails. A finite union of further compacts covers the early
laws at the same tolerance.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace KPZDirectedLandscape.KPZFixedPoint

private theorem weakLaw_eventually_box {m : ℕ} (μ : ℕ → ProbabilityMeasure (Fin m → ℝ))
    (F : Fin m → ℝ → ℝ)
    (hF : ∀ i b, Tendsto (fun n => (μ n : Measure (Fin m → ℝ)).real {y | y i ≤ b})
      atTop (𝓝 (F i b)))
    (hLeft : ∀ i, Tendsto (F i) atBot (𝓝 0))
    (hRight : ∀ i, Tendsto (F i) atTop (𝓝 1)) (e : ℝ) (he : 0 < e) :
    ∃ K : Set (Fin m → ℝ), IsCompact K ∧
      ∀ᶠ n in atTop, (μ n : Measure (Fin m → ℝ)).real Kᶜ ≤ e := by
  let d := e / ((m : ℝ) + 1)
  have hd : 0 < d := by dsimp [d]; positivity
  have hlo (i : Fin m) : ∃ a : ℝ, F i a < d / 2 :=
    ((hLeft i).eventually_lt_const (half_pos hd)).exists
  have hhi (i : Fin m) : ∃ b : ℝ, 1 - d / 2 < F i b :=
    ((hRight i).eventually_const_lt (by linarith)).exists
  choose a ha using hlo
  choose b hb using hhi
  let L (i : Fin m) : Set (Fin m → ℝ) := {y | y i ≤ a i}
  let U (i : Fin m) : Set (Fin m → ℝ) := {y | y i ≤ b i}
  let K := Set.pi univ (fun i => Icc (a i) (b i))
  refine ⟨K, isCompact_univ_pi (fun _ => isCompact_Icc), ?_⟩
  have ht : ∀ᶠ n in atTop, ∀ i, (μ n : Measure (Fin m → ℝ)).real (L i) < d / 2 ∧
      1 - d / 2 < (μ n : Measure (Fin m → ℝ)).real (U i) :=
    eventually_all.mpr fun i =>
      ((hF i (a i)).eventually_lt_const (ha i)).and ((hF i (b i)).eventually_const_lt (hb i))
  filter_upwards [ht] with n hn
  let ν : Measure (Fin m → ℝ) := μ n
  have hKU : Kᶜ ⊆ ⋃ i, L i ∪ (U i)ᶜ := by
    intro y hy
    simp only [K, mem_compl_iff, mem_univ_pi, mem_Icc, not_forall, not_and_or, not_le] at hy
    obtain ⟨i, hi⟩ := hy
    apply mem_iUnion.mpr
    refine ⟨i, ?_⟩
    change y i ≤ a i ∨ ¬ y i ≤ b i
    exact hi.imp le_of_lt (fun h => not_le.mpr h)
  have hu (i : Fin m) : MeasurableSet (U i) := measurable_pi_apply i measurableSet_Iic
  calc
    ν.real Kᶜ ≤ ν.real (⋃ i, L i ∪ (U i)ᶜ) := measureReal_mono hKU
    _ ≤ ∑ i, ν.real (L i ∪ (U i)ᶜ) := measureReal_iUnion_fintype_le _
    _ ≤ ∑ _i : Fin m, d := by
      refine Finset.sum_le_sum fun i _ => (measureReal_union_le _ _).trans ?_
      rw [probReal_compl_eq_one_sub (hu i)]
      obtain ⟨h₁, h₂⟩ := hn i
      change ν.real (L i) < d / 2 at h₁
      change 1 - d / 2 < ν.real (U i) at h₂
      linarith
    _ ≤ e := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      calc
        (m : ℝ) * d ≤ ((m : ℝ) + 1) * d := by gcongr; linarith
        _ = e := by dsimp [d]; field_simp

theorem weakLaw_tight_of_coordinate_limits {m : ℕ} (μ : ℕ → ProbabilityMeasure (Fin m → ℝ))
    (F : Fin m → ℝ → ℝ)
    (hF : ∀ i b, Tendsto (fun n => (μ n : Measure (Fin m → ℝ)).real {y | y i ≤ b})
      atTop (𝓝 (F i b)))
    (hLeft : ∀ i, Tendsto (F i) atBot (𝓝 0))
    (hRight : ∀ i, Tendsto (F i) atTop (𝓝 1)) :
    IsTightMeasureSet (range fun n => (μ n : Measure (Fin m → ℝ))) := by
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  intro ε hε
  by_cases htop : ε = ∞
  · exact ⟨∅, isCompact_empty, fun _ _ => htop ▸ le_top⟩
  obtain ⟨K, hK, hLate⟩ := weakLaw_eventually_box μ F hF hLeft hRight ε.toReal
    (ENNReal.toReal_pos hε.ne' htop)
  obtain ⟨N, hN⟩ := eventually_atTop.mp hLate
  have hEarly (n : ℕ) : ∃ A : Set (Fin m → ℝ), IsCompact A ∧
      (μ n : Measure (Fin m → ℝ)) Aᶜ ≤ ε := by
    have ht := isTightMeasureSet_singleton (μ := (μ n : Measure (Fin m → ℝ)))
    obtain ⟨A, hA, hAμ⟩ :=
      isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp ht ε hε
    exact ⟨A, hA, hAμ _ (mem_singleton _)⟩
  choose A hAc hAε using hEarly
  let B := ⋃ n ∈ Iio N, A n
  have hB : IsCompact B := (finite_Iio N).isCompact_biUnion (fun n _ => hAc n)
  refine ⟨K ∪ B, hK.union hB, ?_⟩
  rintro _ ⟨n, rfl⟩
  by_cases hn : N ≤ n
  · refine (measure_mono (compl_subset_compl.mpr subset_union_left)).trans ?_
    exact (ENNReal.toReal_le_toReal (measure_ne_top _ _) htop).mp (hN n hn)
  · have hs : A n ⊆ B := subset_biUnion_of_mem (not_le.mp hn)
    exact (measure_mono (compl_subset_compl.mpr (hs.trans subset_union_right))).trans (hAε n)

end KPZDirectedLandscape.KPZFixedPoint
