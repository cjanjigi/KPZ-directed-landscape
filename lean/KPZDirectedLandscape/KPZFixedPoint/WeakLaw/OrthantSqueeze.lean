module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

/-!
# Recovering orthant probabilities from a weak limit

Portmanteau compares the limiting probability to closed orthants below the
threshold and to open orthants above it. Threshold continuity identifies the
probability of the closed orthant at the desired threshold.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace KPZDirectedLandscape.KPZFixedPoint

private theorem weakLaw_closed_orthant {m : ℕ} (b : Fin m → ℝ) :
    IsClosed (Iic b) := by
  have he : Iic b = ⋂ i, (fun x : Fin m → ℝ => x i) ⁻¹' Iic (b i) := by
    ext x
    simp only [mem_Iic, mem_iInter, mem_preimage, Pi.le_def]
  rw [he]
  exact isClosed_iInter fun i => isClosed_Iic.preimage (continuous_apply i)

private theorem weakLaw_open_orthant {m : ℕ} (b : Fin m → ℝ) :
    IsOpen {x : Fin m → ℝ | ∀ i, x i < b i} := by
  have he : {x : Fin m → ℝ | ∀ i, x i < b i} =
      ⋂ i, (fun x : Fin m → ℝ => x i) ⁻¹' Iio (b i) := by
    ext x
    simp only [mem_ofPred_eq, mem_iInter, mem_preimage, mem_Iio]
  rw [he]
  exact isOpen_iInter_of_finite fun i => isOpen_Iio.preimage (continuous_apply i)

theorem weakLaw_orthant_of_tendsto {m : ℕ} {μ : ℕ → ProbabilityMeasure (Fin m → ℝ)}
    {ν : ProbabilityMeasure (Fin m → ℝ)} (hμ : Tendsto μ atTop (𝓝 ν))
    (F : (Fin m → ℝ) → ℝ) (hF : Continuous F)
    (hOrth : ∀ b, Tendsto (fun n => (μ n : Measure (Fin m → ℝ)).real (Iic b))
      atTop (𝓝 (F b))) (b : Fin m → ℝ) :
    (ν : Measure (Fin m → ℝ)).real (Iic b) = F b := by
  let G := ENNReal.ofReal ∘ F
  have hG : Continuous G := ENNReal.continuous_ofReal.comp hF
  have ht (a : Fin m → ℝ) : Tendsto (fun n => (μ n : Measure (Fin m → ℝ)) (Iic a))
      atTop (𝓝 (G a)) := by
    have h := (ENNReal.continuous_ofReal.tendsto (F a)).comp (hOrth a)
    have he (n : ℕ) : ENNReal.ofReal ((μ n : Measure (Fin m → ℝ)).real (Iic a)) =
        (μ n : Measure (Fin m → ℝ)) (Iic a) := ofReal_measureReal (measure_ne_top _ _)
    simpa only [G, Function.comp_def, he] using h
  let db (δ : ℝ) : Fin m → ℝ := fun i => b i - δ
  let ub (δ : ℝ) : Fin m → ℝ := fun i => b i + δ
  have hdb : Tendsto (G ∘ db) (𝓝[>] (0 : ℝ)) (𝓝 (G b)) := by
    have hc : Continuous db := continuous_pi fun i => continuous_const.sub continuous_id
    simpa only [Function.comp_apply, db, sub_zero] using
      ((hG.comp hc).tendsto (0 : ℝ)).mono_left
        (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  have hub : Tendsto (G ∘ ub) (𝓝[>] (0 : ℝ)) (𝓝 (G b)) := by
    have hc : Continuous ub := continuous_pi fun i => continuous_const.add continuous_id
    simpa only [Function.comp_apply, ub, add_zero] using
      ((hG.comp hc).tendsto (0 : ℝ)).mono_left
        (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  have hpos : ∀ᶠ δ : ℝ in 𝓝[>] (0 : ℝ), 0 < δ := self_mem_nhdsWithin
  have hLower : G b ≤ (ν : Measure (Fin m → ℝ)) (Iic b) := by
    apply le_of_tendsto hdb
    filter_upwards [hpos] with δ hδ
    have hc := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hμ (weakLaw_closed_orthant (db δ))
    rw [(ht (db δ)).limsup_eq] at hc
    exact hc.trans (measure_mono (Iic_subset_Iic.mpr fun i => sub_le_self _ hδ.le))
  have hUpper : (ν : Measure (Fin m → ℝ)) (Iic b) ≤ G b := by
    apply ge_of_tendsto hub
    filter_upwards [hpos] with δ hδ
    let A : Set (Fin m → ℝ) := {y | ∀ i, y i < ub δ i}
    have h₁ : Iic b ⊆ A := fun _ hy i => (hy i).trans_lt (lt_add_of_pos_right _ hδ)
    have h₂ : A ⊆ Iic (ub δ) := fun _ hy i => (hy i).le
    have hp := ProbabilityMeasure.le_liminf_measure_open_of_tendsto hμ (weakLaw_open_orthant (ub δ))
    have hm : (atTop : Filter ℕ).liminf (fun n => (μ n : Measure (Fin m → ℝ)) A) ≤
        (atTop : Filter ℕ).liminf (fun n => (μ n : Measure (Fin m → ℝ)) (Iic (ub δ))) :=
      liminf_le_liminf (Eventually.of_forall fun _ => measure_mono h₂)
    rw [(ht (ub δ)).liminf_eq] at hm
    exact (measure_mono h₁).trans (hp.trans hm)
  have he := le_antisymm hUpper hLower
  have hNonneg : 0 ≤ F b := ge_of_tendsto (hOrth b) (Eventually.of_forall fun _ => measureReal_nonneg)
  simpa only [measureReal_def, G, Function.comp_apply, ENNReal.toReal_ofReal hNonneg] using
    congrArg ENNReal.toReal he

end KPZDirectedLandscape.KPZFixedPoint
