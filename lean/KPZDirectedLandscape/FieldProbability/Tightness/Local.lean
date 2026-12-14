module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Measure.Tight
public import Mathlib.Topology.Compactness.SigmaCompact
public import Mathlib.Topology.MetricSpace.Isometry
public import Mathlib.Topology.MetricSpace.Pseudo.Pi
import KPZDirectedLandscape.FieldProbability.Exhaustion.Restrictions
import KPZDirectedLandscape.FieldProbability.Tightness.Window
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-! Local eventual moment estimates give tightness in the compact-open topology. -/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace KPZDirectedLandscape.FieldProbability

/-- Local eventual moment estimates give tightness on a locally compact subspace
of finite dimensional real coordinate space. -/
theorem isTightMeasureSet_of_local_increment_moments {X : Type*} [MetricSpace X]
    [LocallyCompactSpace X] [SigmaCompactSpace X] {d : ℕ} (hd : 0 < d)
    (e : X → (Fin d → ℝ)) (he : Isometry e)
    (μ : ℕ → ProbabilityMeasure C(X, ℝ)) (p q : ℝ) (hp : 0 < p) (hq : (d : ℝ) < q)
    (hlocal : ∀ K : Set X, IsCompact K → K.Nonempty →
      ∃ (o : K) (A : ℝ≥0), ∀ᶠ n in atTop,
        (∫⁻ f, ENNReal.ofReal (|f o| ^ p) ∂(μ n : Measure C(X, ℝ)) ≤ A) ∧
        ∀ x y : K, ∫⁻ f, ENNReal.ofReal (dist (f x) (f y) ^ p) ∂(μ n : Measure C(X, ℝ)) ≤
          ENNReal.ofReal ((A : ℝ) * dist (x : X) (y : X) ^ q)) :
    IsTightMeasureSet (range fun n => (μ n : Measure C(X, ℝ))) := by
  let pNN := p.toNNReal
  have hpNN : (pNN : ℝ) = p := Real.coe_toNNReal p hp.le
  have hpNNPos : 0 < pNN := by
    change 0 < (pNN : ℝ)
    rwa [hpNN]
  obtain ⟨b, hb₀, hb₁⟩ := exists_between (div_pos (sub_pos.mpr hq) hp)
  let β := b.toNNReal
  have hβ : (β : ℝ) ∈ Ioo 0 ((q - d) / (pNN : ℝ)) := by
    rw [Real.coe_toNNReal b hb₀.le, hpNN]
    exact ⟨hb₀, hb₁⟩
  let E := CompactExhaustion.choice X
  have hwindow (j : ℕ) :
      IsTightMeasureSet (range fun n => ((μ n).map (fun f => f.restrict (E j)) :
        Measure C(E j, ℝ))) := by
    let K := E j
    let ν (n : ℕ) := (μ n).map (fun f => f.restrict K)
    change IsTightMeasureSet (range fun n => (ν n : Measure C(K, ℝ)))
    by_cases hne : K.Nonempty
    · have hK : IsCompact K := E.isCompact j
      obtain ⟨o, A, hmoment⟩ := hlocal K hK hne
      obtain ⟨N, hN⟩ := eventually_atTop.mp hmoment
      have htail : IsTightMeasureSet (range fun n : Ici N => (ν n : Measure C(K, ℝ))) := by
        refine isTightMeasureSet_of_restrict_increment_moments hd e he K hK o
          (fun n : Ici N => μ n) pNN β q hpNNPos hq hβ A ?_ ?_
        · intro n
          rw [hpNN]
          exact (hN n n.property).1
        · intro n x y
          rw [hpNN]
          exact (hN n n.property).2 x y
      let : CompactSpace K := isCompact_iff_compactSpace.mp hK
      -- Adjoin one tight singleton at a time down to index zero.
      have add_prefix (m : ℕ) :
          IsTightMeasureSet (range fun n : Ici m => (ν n : Measure C(K, ℝ))) →
            IsTightMeasureSet (range fun n => (ν n : Measure C(K, ℝ))) := by
        induction m with
        | zero =>
            intro ht
            refine ht.subset ?_
            rintro _ ⟨n, rfl⟩
            exact ⟨⟨n, Nat.zero_le n⟩, rfl⟩
        | succ m ih =>
            intro ht
            have hm : IsTightMeasureSet ({(ν m : Measure C(K, ℝ))} : Set _) :=
              isTightMeasureSet_singleton
            apply ih
            refine (hm.union ht).subset ?_
            rintro _ ⟨n, rfl⟩
            rcases eq_or_lt_of_le (show m ≤ (n : ℕ) from n.property) with hn | hn
            · exact Or.inl (congrArg (fun k : ℕ => (ν k : Measure C(K, ℝ))) hn.symm)
            · exact Or.inr ⟨⟨n, hn⟩, rfl⟩
      exact add_prefix N htail
    · let : IsEmpty K := ⟨fun x => hne ⟨x, x.property⟩⟩
      exact IsTightMeasureSet.of_compactSpace
  rw [range_comp' (fun ν : ProbabilityMeasure C(X, ℝ) => (ν : Measure C(X, ℝ))) μ]
  refine isTightMeasureSet_of_restrict_exhaustion E (range μ) fun j => ?_
  rw [← range_comp']
  exact hwindow j

end KPZDirectedLandscape.FieldProbability
