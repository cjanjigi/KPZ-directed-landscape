module

public import KPZDirectedLandscape.Brownian.Fdd.Increment

import all KPZDirectedLandscape.Brownian.Contact.Minimum
import KPZDirectedLandscape.Brownian.Window.Independence
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Independence.Basic

/-! The attained minimum gap on a compact interval strictly to the right of
the Brownian pin has zero mass at each real value (ls:475). -/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace KPZDirectedLandscape.Brownian

private theorem map_contact_height {W : PathLaw} {m : ℝ}
    (hW : is_two_sided_brownian 2 m W) {a : ℝ} (ha : 0 < a) :
    (W : Measure C(ℝ, ℝ)).map (fun f => f a) = gaussianReal (m * a) (2 * a.toNNReal) := by
  have heq : (fun f : C(ℝ, ℝ) => f a) =ᵐ[(W : Measure C(ℝ, ℝ))] (fun f => f a - f 0) := by
    filter_upwards [hW.1] with f hf
    rw [hf, sub_zero]
  rw [Measure.map_congr heq]
  simpa only [sub_zero, abs_of_pos ha] using (hasLaw_increment hW 0 a).map_eq

theorem measure_barrier_min_eq_zero {W : PathLaw} {m : ℝ}
    (hW : is_two_sided_brownian 2 m W) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (g : C(ℝ, ℝ)) (z : ℝ) :
    (W : Measure C(ℝ, ℝ))
      {f | IsLeast ((fun t => f t - g t) '' Icc a b) z} = 0 := by
  let T : ℝ≥0 := ⟨b - a, sub_nonneg.mpr hab⟩
  let P : Measure C(ℝ, ℝ) := W
  let X (f : C(ℝ, ℝ)) := f a
  let Y := contactMinimum a T g ∘ window a T
  have hX : Measurable X := ContinuousMap.measurable_eval a
  have hMinimum := measurable_contactMinimum a T g
  have hY : Measurable Y := hMinimum.comp (measurable_window a T)
  have hIndep : IndepFun Y X P :=
    ((indepFun_eval_window hW ha.le T).comp measurable_id hMinimum).symm
  have hJoint : P.map (fun f => (Y f, X f)) = (P.map Y).prod (P.map X) :=
    (indepFun_iff_map_prod_eq_prod_map_map hY.aemeasurable hX.aemeasurable).mp hIndep
  have hLaw : P.map X = gaussianReal (m * a) (2 * a.toNNReal) := map_contact_height hW ha
  have hVariance : (2 : ℝ≥0) * a.toNNReal ≠ 0 :=
    mul_ne_zero (by norm_num) (Real.toNNReal_pos.mpr ha).ne'
  let : NullSingletonClass (gaussianReal (m * a) (2 * a.toNNReal)) :=
    nullSingletonClass_gaussianReal hVariance
  let A : Set (ℝ × ℝ) := (fun p : ℝ × ℝ => p.2 + p.1) ⁻¹' {z}
  have hA : MeasurableSet A := (measurable_snd.add measurable_fst) (measurableSet_singleton z)
  have hEvent : {f | IsLeast ((fun t => f t - g t) '' Icc a b) z} =
      (fun f => (Y f, X f)) ⁻¹' A := by
    ext f
    exact (isLeast_contactGap_window hab g f).isLeast_iff_eq
  change P _ = 0
  rw [hEvent, ← Measure.map_apply (hY.prodMk hX) hA, hJoint, hLaw, Measure.prod_apply hA]
  have hFiber (y : ℝ) : (fun x : ℝ => (y, x)) ⁻¹' A = {z - y} := by
    ext x
    change x + y = z ↔ x = z - y
    exact eq_sub_iff_add_eq.symm
  simp only [hFiber, measure_singleton, lintegral_zero]

end KPZDirectedLandscape.Brownian
