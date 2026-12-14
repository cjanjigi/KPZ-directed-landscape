module

public import KPZDirectedLandscape.KPZFixedPoint.SingleWedge.OffSite
public import KPZDirectedLandscape.Airy.MqrScale.ZeroWedgeScale
import KPZDirectedLandscape.KPZFixedPoint.Scaling.Rescale
import KPZDirectedLandscape.KPZFixedPoint.Recenter.Translation

/-!
The literal single wedge at zero agrees with KP3's zero wedge. Scaling a wedge
about its peak gives this same unit wedge. Spatial and height scaling convert
its unit-time parabolic shift into the shift at duration `r`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace KPZDirectedLandscape.KPZFixedPoint

/-- The literal single wedge has the unit-time GUE law at its peak. -/
theorem mqrCdfOne_zeroWedge_eq_tracyWidomGUE (b : ℝ) :
    mqrCdfOne (singleWedge 0 0) ⟨1, zero_lt_one⟩ 0 b = Airy.tracyWidomGUE b := by
  have h := Airy.mqrCdf_zeroWedge_eq_tracyWidomGUE ⟨1, zero_lt_one⟩ b
  change mqrCdfOne (singleWedge 0 0) ⟨1, zero_lt_one⟩ 0 b =
    Airy.tracyWidomGUE (b * (1 : ℝ) ^ (-(1 / 3) : ℝ)) at h
  simpa only [Real.one_rpow, mul_one] using h

private theorem singleWedge_rescale (q : TASEP.Positive) (x a y : ℝ) :
    rescaleWedge q y a (singleWedge x a) = singleWedge ((x - y) / q.val ^ 2) 0 := by
  classical
  have hs : (rescaleWedge q y a (singleWedge x a)).sites =
      (singleWedge ((x - y) / q.val ^ 2) 0).sites := by
    change ({x} : Finset ℝ).image (fun z => (z - y) / q.val ^ 2) = {_}
    rw [Finset.image_singleton]
  have hh (i : (rescaleWedge q y a (singleWedge x a)).sites) :
      (rescaleWedge q y a (singleWedge x a)).height i = 0 := by
    change (a - a) / q.val = 0
    simp
  generalize rescaleWedge q y a (singleWedge x a) = H at hs hh ⊢
  cases H with
  | mk s hnonempty hheight =>
    change s = {(x - y) / q.val ^ 2} at hs
    subst s
    have he : hheight = fun _ => 0 := funext hh
    subst hheight
    rfl

/-- The one-point single-wedge CDF is the unit wedge CDF at the shifted threshold. -/
theorem mqrCdfOne_singleWedge (r : TASEP.Positive) (x a y b : ℝ) :
    mqrCdfOne (singleWedge x a) r y b =
      mqrCdfOne (singleWedge 0 0) ⟨1, zero_lt_one⟩ 0
        (r.val ^ (-(1 / 3) : ℝ) * (b - a + (y - x) ^ 2 / r.val)) := by
  let q : TASEP.Positive := ⟨r.val ^ (1 / 3 : ℝ), Real.rpow_pos_of_pos r.property _⟩
  have hq : q.val ^ 3 = r.val := by
    change (r.val ^ (1 / 3 : ℝ)) ^ (3 : ℕ) = r.val
    rw [← Real.rpow_mul_natCast r.property.le]
    norm_num
  have hr : (⟨q.val ^ 3, pow_pos q.property _⟩ : TASEP.Positive) = r := Subtype.ext hq
  have hscale := mqrCdfOne_rescale q (singleWedge x a) y a b
  rw [hr, singleWedge_rescale] at hscale
  rw [hscale]
  let p := (x - y) / q.val ^ 2
  change mqrCdfOne (singleWedge p 0) _ 0 _ = _
  have ht := mqrCdf_translate (singleWedge p 0) ⟨1, zero_lt_one⟩ p (fun _ : Fin 1 => 0)
    (fun _ _ hij => (hij.ne (Subsingleton.elim _ _)).elim) (fun _ => (b - a) / q.val)
  rw [singleWedge_rescale, sub_self, zero_div] at ht
  have he : mqrCdfOne (singleWedge p 0) ⟨1, zero_lt_one⟩ 0 ((b - a) / q.val) =
      mqrCdfOne (singleWedge 0 0) ⟨1, zero_lt_one⟩ (0 - p) ((b - a) / q.val) := ht
  rw [he, singleWedge_unit_offSite]
  congr 1
  have hinv : r.val ^ (-(1 / 3) : ℝ) = q.val⁻¹ := Real.rpow_neg r.property.le _
  rw [hinv, ← hq]
  dsimp only [p]
  field_simp [q.property.ne']
  ring

end KPZDirectedLandscape.KPZFixedPoint

end
