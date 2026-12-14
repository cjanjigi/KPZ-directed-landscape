module

public import KPZDirectedLandscape.Frozen.Defs.MqrCdf
public import KPZDirectedLandscape.KPZFixedPoint.Order.GlobalRounding
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import KPZDirectedLandscape.KPZFixedPoint.Threshold.Continuity
import KPZDirectedLandscape.KPZFixedPoint.WeakLaw.ArrayLaws
import KPZDirectedLandscape.KPZFixedPoint.WeakLaw.OrthantSqueeze
import KPZDirectedLandscape.KPZFixedPoint.WeakLaw.ProperMarginals
import KPZDirectedLandscape.KPZFixedPoint.WeakLaw.Subsequences
import KPZDirectedLandscape.KPZFixedPoint.WeakLaw.TightBoxes
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.MeasurableSpace.Pi
import Mathlib.Order.Interval.Set.Pi

/-!
# Existence and uniqueness of the finite-array law

A weak subsequential limit of the packed laws has the prescribed CDF.
Lower orthants generate the product Borel sigma algebra and exhaust the
space along the constant natural thresholds, including for an empty array.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace KPZDirectedLandscape.KPZFixedPoint

open MeasurableSpace

private theorem weakLaw_real_Iic_spanning : IsCountablySpanning (range (Iic : ℝ → Set ℝ)) := by
  refine ⟨fun n => Iic (n : ℝ), fun n => mem_range_self (n : ℝ), eq_univ_of_forall ?_⟩
  intro x
  obtain ⟨n, hn⟩ := exists_nat_ge x
  exact mem_iUnion.mpr ⟨n, hn⟩

private theorem weakLaw_generateFrom_orthants (m : ℕ) :
    (inferInstance : MeasurableSpace (Fin m → ℝ)) =
      generateFrom (range (Iic : (Fin m → ℝ) → Set (Fin m → ℝ))) := by
  let C := fun _ : Fin m => range (Iic : ℝ → Set ℝ)
  have he : Set.pi univ '' Set.pi univ C = range (Iic : (Fin m → ℝ) → Set (Fin m → ℝ)) := by
    ext A
    constructor
    · rintro ⟨s, hs, rfl⟩
      have hh (i : Fin m) : ∃ t : ℝ, Iic t = s i := hs i (mem_univ i)
      choose b hb using hh
      refine ⟨b, ?_⟩
      rw [← pi_univ_Iic]
      exact congrArg (Set.pi univ) (funext hb)
    · rintro ⟨b, rfl⟩
      exact ⟨fun i => Iic (b i), fun i _ => mem_range_self (b i), pi_univ_Iic _⟩
  rw [← he]
  exact (generateFrom_eq_pi (C := C) (fun _ => (borel_eq_generateFrom_Iic ℝ).symm)
    (fun _ => weakLaw_real_Iic_spanning)).symm

private theorem weakLaw_orthants_piSystem (m : ℕ) :
    IsPiSystem (range (Iic : (Fin m → ℝ) → Set (Fin m → ℝ))) := by
  rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ _
  exact ⟨a ⊓ b, Iic_inter_Iic.symm⟩

private theorem weakLaw_orthants_spanning (m : ℕ) :
    (⋃ n : ℕ, Iic (fun _ : Fin m => (n : ℝ))) = univ := by
  classical
  refine eq_univ_of_forall fun x => ?_
  choose N hN using fun i : Fin m => exists_nat_ge (x i)
  refine mem_iUnion.mpr ⟨Finset.univ.sup N, fun i => (hN i).trans ?_⟩
  change (N i : ℝ) ≤ (Finset.univ.sup N : ℕ)
  exact_mod_cast Finset.le_sup (f := N) (Finset.mem_univ i)

private theorem weakLaw_eq_of_orthants {m : ℕ} (μ ν : ProbabilityMeasure (Fin m → ℝ))
    (h : ∀ b, (μ : Measure (Fin m → ℝ)).real (Iic b) = (ν : Measure (Fin m → ℝ)).real (Iic b)) :
    μ = ν := by
  apply ProbabilityMeasure.toMeasure_injective
  refine Measure.ext_of_generateFrom_of_iUnion (range Iic)
    (fun n : ℕ => Iic (fun _ : Fin m => (n : ℝ))) (weakLaw_generateFrom_orthants m)
    (weakLaw_orthants_piSystem m) (weakLaw_orthants_spanning m)
    (fun _ => mem_range_self _) (fun _ => measure_ne_top _ _) ?_
  rintro _ ⟨b, rfl⟩
  rw [← ofReal_measureReal (measure_ne_top (μ : Measure (Fin m → ℝ)) (Iic b)),
    ← ofReal_measureReal (measure_ne_top (ν : Measure (Fin m → ℝ)) (Iic b)), h b]

theorem existsUnique_mqrCdf_law_of_inputs
    (h_mqrCdf_le_of_wedgeValue_le :
      ∀ {m : ℕ} (f g : FiniteWedge) (r : TASEP.Positive)
        (ξ : Fin m → ℝ) (hξ : StrictMono ξ) (b : Fin m → ℝ)
        (_hfg : ∀ x, wedgeValue f x ≤ wedgeValue g x),
        mqrCdf g r ξ hξ b ≤ mqrCdf f r ξ hξ b)
    {m : ℕ} (h : FiniteWedge) (r : TASEP.Positive)
    (ξ : Fin m → ℝ) (hξ : StrictMono ξ) :
    ∃! μ : ProbabilityMeasure (Fin m → ℝ), ∀ b : Fin m → ℝ,
      (μ : Measure (Fin m → ℝ)).real (Iic b) = mqrCdf h r ξ hξ b := by
  let μ n := weakLawArray h (weakLawMesh n) r ξ
  have ht := weakLaw_tight_of_coordinate_limits μ (fun i => mqrCdfOne h r (ξ i))
    (weakLawArray_tendsto_coordinate h r ξ)
    (fun i => weakLaw_marginal_atBot_of_inputs h_mqrCdf_le_of_wedgeValue_le h r (ξ i))
    (fun i => weakLaw_marginal_atTop h r (ξ i))
  obtain ⟨ν, k, hk, hν⟩ := weakLaw_subsequence μ ht
  have hCDF : ∀ b, (ν : Measure (Fin m → ℝ)).real (Iic b) = mqrCdf h r ξ hξ b :=
    weakLaw_orthant_of_tendsto hν _ (continuous_mqrCdf_thresholds h r ξ hξ)
      (fun b => (weakLawArray_tendsto_orthant h r ξ hξ b).comp hk.tendsto_atTop)
  exact ⟨ν, hCDF, fun ρ hρ => weakLaw_eq_of_orthants ρ ν fun b => (hρ b).trans (hCDF b).symm⟩

end KPZDirectedLandscape.KPZFixedPoint
