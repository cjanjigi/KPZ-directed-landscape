module

public import KPZDirectedLandscape.KPZFixedPoint.Recenter.Rightmost
import KPZDirectedLandscape.Airy.MqrWedge.ZeroWedge
import KPZDirectedLandscape.Fredholm.Conjugation.Diagonal
import KPZDirectedLandscape.KPZFixedPoint.AiryUnit.VerticalLine
import KPZDirectedLandscape.KPZFixedPoint.Domains.LiteralSeries
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
For a wedge at zero the common height is its hitting height. At unit time,
completing the cubes in the two Airy factors translates both heights by the
square of the observation position. The exponential factors conjugate the
translated kernel, preserving the Fredholm determinant.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace KPZDirectedLandscape.KPZFixedPoint

/-- The finite wedge supported at `x` with height `a`. -/
def singleWedge (x a : ℝ) : FiniteWedge :=
  ⟨{x}, Finset.singleton_nonempty x, fun _ => a⟩

private theorem singleWedge_site_zero (i : (singleWedge 0 0).sites) : (i : ℝ) = 0 :=
  Finset.mem_singleton.mp i.property

private instance : Unique (singleWedge 0 0).sites where
  default := ⟨0, Finset.mem_singleton_self 0⟩
  uniq i := Subtype.ext (singleWedge_site_zero i)

private theorem singleWedge_grid_dirac :
    gridGaussian (singleWedge 0 0).sites = Measure.dirac (fun _ => (0 : ℝ)) := by
  classical
  have hvar (i : (singleWedge 0 0).sites) :
      gridIncrementVariance (singleWedge 0 0).sites i = 0 := by
    simp [gridIncrementVariance, singleWedge_site_zero i]
  unfold gridGaussian
  simp only [hvar, gaussianReal_zero_var]
  apply Measure.pi_eq
  intro s hs
  rw [Fintype.prod_unique, Measure.dirac_apply' _ (MeasurableSet.univ_pi hs),
    Measure.dirac_apply' _ (hs default)]
  simp [Set.indicator, Unique.forall_iff]

private theorem singleWedge_hit (left : Bool) (r : TASEP.Positive) (x z v : ℝ) :
    hittingAiryKernel (singleWedge 0 0) left r x z v =
      if z ≤ 0 then airyKernel r x z v else 0 := by
  rw [hittingAiryKernel, Fintype.sum_unique, singleWedge_grid_dirac, integral_dirac]
  have ht (i : (singleWedge 0 0).sites) : sideDistance left i = 0 := by
    cases left <;> simp [sideDistance, singleWedge_site_zero i]
  have hB (i : (singleWedge 0 0).sites) :
      gridBrownian (singleWedge 0 0).sites (fun _ => 0) i = 0 := by
    simp [gridBrownian, singleWedge_site_zero i]
  have hh (i : (singleWedge 0 0).sites) : (singleWedge 0 0).height i = 0 := rfl
  simp [hittingAiryIntegrand, ht, hB, hh]

private theorem singleWedge_heightIntegrand (r : TASEP.Positive) (x : ℝ)
    (u v : Fin 1 × ℝ) (z : ℝ) :
    mqrHeightIntegrand (singleWedge 0 0) r (fun _ => x) u v z =
      (Iic (0 : ℝ)).indicator (fun z => airyKernel r (-x) z u.2 * airyKernel r x z v.2) z := by
  by_cases hz : z ≤ 0 <;> simp [mqrHeightIntegrand, singleWedge_hit, Set.indicator, hz]

private theorem singleWedge_kernel (r : TASEP.Positive) (x : ℝ)
    (hx : StrictMono (fun _ : Fin 1 => x)) (u v : Fin 1 × ℝ) :
    mqrExtendedKernel (singleWedge 0 0) r (fun _ => x) hx u v =
      ∫ z in Iic (0 : ℝ), airyKernel r (-x) z u.2 * airyKernel r x z v.2 := by
  have huv : ¬ u.1 < v.1 := (Subsingleton.elim u.1 v.1) ▸ lt_irrefl _
  simp only [mqrExtendedKernel, orderedHeat, dite_eq_right huv, sub_zero,
    singleWedge_heightIntegrand, integral_indicator measurableSet_Iic]

private abbrev singleUnitTime : TASEP.Positive := ⟨1, zero_lt_one⟩

private theorem singleStrictMono (x : ℝ) : StrictMono (fun _ : Fin 1 => x) := by
  intro i j hij
  exact ((Subsingleton.elim i j).not_lt hij).elim

private theorem singleWedge_airyProduct (x z u v : ℝ) :
    airyKernel singleUnitTime (-x) z u * airyKernel singleUnitTime x z v =
      Real.exp (x * (v - u)) *
        (airyKernel singleUnitTime 0 z (u + x ^ 2) * airyKernel singleUnitTime 0 z (v + x ^ 2)) := by
  rw [show airyKernel singleUnitTime x z v = airyKernel singleUnitTime (-(-x)) z v by rw [neg_neg],
    airyKernel_unit_neg_eq x, airyKernel_unit_neg_eq (-x)]
  simp only [airyKernel_unit_zero_eq_airyAi, sub_zero]
  rw [show u - z + x ^ 2 = u + x ^ 2 - z by ring,
    show v - z + (-x) ^ 2 = v + x ^ 2 - z by ring]
  rw [mul_mul_mul_comm, ← Real.exp_add]
  congr 2
  ring

private def singleWedge_translateHeight (s : ℝ) (u : Fin 1 × ℝ) : Fin 1 × ℝ :=
  (u.1, u.2 + s)

private noncomputable def singleWedge_weight (x : ℝ) (u : Fin 1 × ℝ) : ℝˣ :=
  Units.mk0 (Real.exp (-x * u.2)) (Real.exp_ne_zero _)

private noncomputable abbrev singleWedge_unitKernel (x : ℝ) : (Fin 1 × ℝ) → (Fin 1 × ℝ) → ℝ :=
  mqrExtendedKernel (singleWedge 0 0) singleUnitTime (fun _ => x) (singleStrictMono x)

private theorem singleWedge_kernel_conjugate (x : ℝ) :
    singleWedge_unitKernel x = Fredholm.conjugate (singleWedge_weight x)
      (fun u v => singleWedge_unitKernel 0 (singleWedge_translateHeight (x ^ 2) u)
        (singleWedge_translateHeight (x ^ 2) v)) := by
  funext u v
  rw [singleWedge_unitKernel, singleWedge_kernel, Fredholm.conjugate, singleWedge_unitKernel,
    singleWedge_kernel]
  simp only [singleWedge_translateHeight, neg_zero]
  simp_rw [singleWedge_airyProduct x, integral_const_mul]
  change Real.exp (x * (v.2 - u.2)) * _ = Real.exp (-x * u.2) * _ * (Real.exp (-x * v.2))⁻¹
  rw [← Real.exp_neg, mul_right_comm, ← Real.exp_add]
  congr 2
  ring

private theorem singleWedge_threshold_translate (s b : ℝ) :
    MeasurePreserving (singleWedge_translateHeight s)
      (fredholmMeasure (fun _ => b)) (fredholmMeasure (fun _ => b + s)) := by
  have h : MeasurePreserving (singleWedge_translateHeight s)
      ((Measure.count : Measure (Fin 1)).prod volume) (Measure.count.prod volume) :=
    (MeasurePreserving.id _).prod (measurePreserving_add_right volume s)
  have he : singleWedge_translateHeight s ⁻¹' {v : Fin 1 × ℝ | b + s < v.2} =
      {v : Fin 1 × ℝ | b < v.2} := by
    ext v
    exact add_lt_add_iff_right s
  have hm := h.restrict_preimage (measurableSet_lt measurable_const measurable_snd :
    MeasurableSet {v : Fin 1 × ℝ | b + s < v.2})
  rw [he] at hm
  exact hm

/-- Shifting the observation at unit time adds the square of its distance to the threshold. -/
theorem singleWedge_unit_offSite (x b : ℝ) :
    mqrCdfOne (singleWedge 0 0) ⟨1, zero_lt_one⟩ x b =
      mqrCdfOne (singleWedge 0 0) ⟨1, zero_lt_one⟩ 0 (b + x ^ 2) := by
  let μ := fredholmMeasure (fun _ : Fin 1 => b)
  let ν := fredholmMeasure (fun _ : Fin 1 => b + x ^ 2)
  let : SigmaFinite μ := Fredholm.sigmaFinite_fredholmMeasure (fun _ : Fin 1 => b)
  let : SigmaFinite ν := Fredholm.sigmaFinite_fredholmMeasure (fun _ : Fin 1 => b + x ^ 2)
  let f := singleWedge_translateHeight (x ^ 2)
  let K := singleWedge_unitKernel 0
  let L := fun u v => K (f u) (f v)
  have hK : Fredholm.IsAdmissible ν K :=
    Airy.isAdmissible_mqrExtendedKernel_zeroWedge singleUnitTime (b + x ^ 2)
  have hconj := singleWedge_kernel_conjugate x
  have hX : Fredholm.IsAdmissible μ (singleWedge_unitKernel x) :=
    isAdmissible_mqrExtendedKernel _ _ _ (singleStrictMono x) _
  have hL : Fredholm.IsAdmissible μ L :=
    (Fredholm.isAdmissible_conjugate_iff (singleWedge_weight x) L).mp (hconj ▸ hX)
  change mqrCdf _ _ _ (singleStrictMono x) _ = mqrCdf _ _ _ (singleStrictMono 0) _
  rw [mqrCdf_eq_detOneSub, mqrCdf_eq_detOneSub]
  change Fredholm.detOneSub (⟨singleWedge_unitKernel x, hX⟩ : Fredholm.Kernel ℝ μ) =
    Fredholm.detOneSub (⟨K, hK⟩ : Fredholm.Kernel ℝ ν)
  calc
    _ = Fredholm.detOneSub (⟨L, hL⟩ : Fredholm.Kernel ℝ μ) := by
      let C : Fredholm.Kernel ℝ μ :=
        ⟨Fredholm.conjugate (singleWedge_weight x) L,
          (Fredholm.isAdmissible_conjugate_iff _ _).mpr hL⟩
      have he : (⟨singleWedge_unitKernel x, hX⟩ : Fredholm.Kernel ℝ μ) = C :=
        Subtype.ext hconj
      rw [he]
      exact Fredholm.detOneSub_conjugate (singleWedge_weight x) ⟨L, hL⟩
    _ = _ := by
      apply tsum_congr
      intro n
      unfold Fredholm.term
      congr 1
      have hm : MeasurePreserving (fun z : Fin n → Fin 1 × ℝ => fun i => f (z i))
          (Fredholm.tupleMeasure μ n) (Fredholm.tupleMeasure ν n) :=
        MeasureTheory.measurePreserving_pi _ _ (fun _ => singleWedge_threshold_translate _ _)
      have hi := (hK.integrable_minor n).aestronglyMeasurable
      rw [← hm.map_eq] at hi
      exact (integral_map hm.measurable.aemeasurable hi).symm.trans
        (by rw [hm.map_eq])

end KPZDirectedLandscape.KPZFixedPoint

end
