module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Measure.Tight
public import Mathlib.Topology.MetricSpace.Isometry
public import Mathlib.Topology.MetricSpace.Pseudo.Pi
import KPZDirectedLandscape.FieldProbability.Ascoli.Tight
import KPZDirectedLandscape.FieldProbability.Boxes.Cover
import KPZDirectedLandscape.FieldProbability.Holder.Moment
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Integral.Lebesgue.Map

/-! Compact-window tightness from an anchor moment and increment moments. -/

public section

open MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace KPZDirectedLandscape.FieldProbability

/-- Uniform anchor and increment moments give tightness of the laws restricted to a compact
window. The Hölder exponent may be fixed independently of the window. -/
theorem isTightMeasureSet_of_restrict_increment_moments {X : Type*} [MetricSpace X]
    {d : ℕ} (hd : 0 < d) (e : X → (Fin d → ℝ)) (he : Isometry e)
    (K : Set X) (hK : IsCompact K) (o : K) {ι : Type*}
    (μ : ι → ProbabilityMeasure C(X, ℝ)) (p β : ℝ≥0) (q : ℝ)
    (hp : 0 < p) (hq : (d : ℝ) < q) (hβ : (β : ℝ) ∈ Ioo 0 ((q - d) / (p : ℝ)))
    (A : ℝ≥0)
    (hanchor : ∀ i, ∫⁻ f, ENNReal.ofReal (|f o| ^ (p : ℝ)) ∂(μ i : Measure C(X, ℝ)) ≤ A)
    (hinc : ∀ i, ∀ x y : K, ∫⁻ f, ENNReal.ofReal (dist (f x) (f y) ^ (p : ℝ))
      ∂(μ i : Measure C(X, ℝ)) ≤ ENNReal.ofReal ((A : ℝ) * dist (x : X) (y : X) ^ q)) :
    IsTightMeasureSet (range fun i => ((μ i).map (fun f => f.restrict K) : Measure C(K, ℝ))) := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have hdReal : 0 < (d : ℝ) := Nat.cast_pos.mpr hd
  have hpReal : 0 < (p : ℝ) := hp
  have hβPos : 0 < β := hβ.1
  obtain ⟨R, hR⟩ := (hK.image he.continuous).isBounded.subset_closedBall (0 : Fin d → ℝ)
  let b := max 1 R
  have hb : 0 < b := zero_lt_one.trans_le (le_max_left 1 R)
  have hbox (x : K) (j : Fin d) : |e x j| ≤ b := by
    have hx : dist (e x) 0 ≤ R := hR (mem_image_of_mem e x.property)
    have hcoord := dist_le_pi_dist (e x) 0 j
    rw [show (0 : Fin d → ℝ) j = 0 from rfl, Real.dist_eq, sub_zero] at hcoord
    exact hcoord.trans (hx.trans (le_max_right 1 R))
  have hcover := exists_finset_cover_of_isometry_pi (fun x : K => e x)
    (he.comp isometry_subtype_coe) b hb hbox
  obtain ⟨B, hB⟩ := exists_holderSeminormPow_moment_le ((4 * b) ^ d) d p q β
    (pow_pos (mul_pos (by norm_num) hb) _) hdReal hp hq hβ
  let ν (i : ι) := (μ i).map (fun f => f.restrict K)
  have hrestrict : Measurable (fun f : C(X, ℝ) => f.restrict K) :=
    (ContinuousMap.continuous_restrict K).measurable
  have hmap (i : ι) (g : C(K, ℝ) → ℝ) (hg : Continuous g) :
      ∫⁻ f, ENNReal.ofReal (g f ^ (p : ℝ)) ∂(ν i : Measure C(K, ℝ)) =
        ∫⁻ f, ENNReal.ofReal (g (f.restrict K) ^ (p : ℝ)) ∂(μ i : Measure C(X, ℝ)) := by
    have hm : Measurable (fun f => ENNReal.ofReal (g f ^ (p : ℝ))) :=
      (ENNReal.continuous_ofReal.comp ((Real.continuous_rpow_const hpReal.le).comp hg)).measurable
    rw [ProbabilityMeasure.toMeasure_map]
    exact lintegral_map hm hrestrict
  let H := A * B (Metric.diam (univ : Set K))
  refine isTightMeasureSet_of_anchor_holder_moments o ν p β hp hβPos (max A H) ?_ ?_
  · intro i
    rw [hmap i (fun f => |f o|) (continuous_abs.comp (continuous_eval_const o))]
    exact (hanchor i).trans (ENNReal.coe_le_coe.mpr (le_max_left A H))
  · intro i
    have hνinc (x y : K) :
        ∫⁻ f, ENNReal.ofReal (dist (f x) (f y) ^ (p : ℝ)) ∂(ν i : Measure C(K, ℝ)) ≤
          ENNReal.ofReal ((A : ℝ) * dist x y ^ q) := by
      rw [hmap i (fun f => dist (f x) (f y))
        ((continuous_eval_const x).dist (continuous_eval_const y))]
      exact hinc i x y
    have hmoment := hB K hcover A (ν i) hνinc
    rw [← ENNReal.coe_mul] at hmoment
    exact hmoment.trans (ENNReal.coe_le_coe.mpr (le_max_right A H))

end KPZDirectedLandscape.FieldProbability
