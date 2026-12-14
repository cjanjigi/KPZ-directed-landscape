module

public import KPZDirectedLandscape.Brownian.Weight.Endpoint
public import KPZDirectedLandscape.Brownian.Window.Coordinates
import KPZDirectedLandscape.Brownian.Window.Independence
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Probability.Independence.Integration

/-! Running the complex endpoint weight back to a deterministic sample on a
measurable event of its past, as used for finite first hits at ls:695–705. -/

public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal Topology

namespace KPZDirectedLandscape.Brownian

private theorem integral_endpointWeight_eq_one {W : PathLaw} (hW : is_two_sided_wiener₂ W)
    (s : ℝ) (T : ℝ≥0) (lam : ℂ) :
    (∫ f, endpointWeight s T lam f ∂(W : Measure C(ℝ, ℝ))) = 1 := by
  let X (f : C(ℝ, ℝ)) := f (s + T) - f s
  have hlaw : HasLaw X (gaussianReal 0 (2 * T)) (W : Measure C(ℝ, ℝ)) := by
    simpa only [X, add_sub_cancel_left, zero_mul, abs_of_nonneg (NNReal.coe_nonneg T),
      Real.toNNReal_coe] using hasLaw_increment hW s (s + T)
  have hmgf : complexMGF X (W : Measure C(ℝ, ℝ)) lam =
      Complex.exp ((↑(T : ℝ) : ℂ) * lam ^ 2) := by
    rw [complexMGF_gaussianReal hlaw]
    congr 1
    push_cast
    ring
  calc
    (∫ f, endpointWeight s T lam f ∂(W : Measure C(ℝ, ℝ))) =
        (complexMGF X (W : Measure C(ℝ, ℝ)) lam) *
          Complex.exp (-((↑(T : ℝ) : ℂ) * lam ^ 2)) := by
      simp only [endpointWeight, ← Complex.exp_neg, Complex.exp_sub, div_eq_mul_inv]
      exact integral_mul_const _ _
    _ = 1 := by rw [hmgf, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero]

private noncomputable def windowWeight (T : ℝ≥0) (lam : ℂ)
    (w : C(Icc (0 : ℝ) (T : ℝ), ℝ)) : ℂ :=
  Complex.exp (lam * (w ⟨T, T.property, le_rfl⟩ : ℂ) - (↑(T : ℝ) : ℂ) * lam ^ 2)

private theorem measurable_windowWeight (T : ℝ≥0) (lam : ℂ) :
    Measurable (windowWeight T lam) := by
  have heval : Measurable (fun w : C(Icc (0 : ℝ) (T : ℝ), ℝ) =>
      w ⟨T, T.property, le_rfl⟩) := ContinuousMap.measurable_eval _
  exact Complex.continuous_exp.measurable.comp
    ((measurable_const.mul (Complex.continuous_ofReal.measurable.comp heval)).sub measurable_const)

private theorem windowWeight_window (s : ℝ) (T : ℝ≥0) (lam : ℂ) (f : C(ℝ, ℝ)) :
    windowWeight T lam (window s T f) = endpointWeight s T lam f := rfl

private theorem indepFun_adjacent_windows {W : PathLaw} (hW : is_two_sided_wiener₂ W)
    (s : ℝ) (U V : ℝ≥0) :
    IndepFun (window s U) (window (s + U) V) (W : Measure C(ℝ, ℝ)) := by
  let starts : Fin 2 → ℝ := ![s, s + U]
  let lengths : Fin 2 → ℝ≥0 := ![U, V]
  have hsep : Disjoint (Ioo s (s + U)) (Ioo (s + U) ((s + U) + V)) :=
    Set.disjoint_left.mpr fun _ hx hy => (not_lt_of_ge hx.2.le) hy.1
  have hdisj : Pairwise fun i j =>
      Disjoint (Ioo (starts i) (starts i + lengths i)) (Ioo (starts j) (starts j + lengths j)) := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · exact hsep
    · exact hsep.symm
    · exact (hij rfl).elim
  exact (iIndepFun_windows hW 2 starts lengths hdisj).indepFun (i := 0) (j := 1) (by decide)

private theorem endpointWeight_split (s : ℝ) {U T : ℝ≥0} (hUT : U ≤ T) (lam : ℂ)
    (f : C(ℝ, ℝ)) :
    endpointWeight s T lam f =
      endpointWeight s U lam f * endpointWeight (s + U) (T - U) lam f := by
  have hcast : ((T - U : ℝ≥0) : ℝ) = (T : ℝ) - U := NNReal.coe_sub hUT
  have hend : s + (U : ℝ) + ((T - U : ℝ≥0) : ℝ) = s + T := by rw [hcast]; ring
  unfold endpointWeight
  rw [← Complex.exp_add, hend, hcast]
  congr 1
  push_cast
  ring

/-- On an event measured through the sample at time s + U, the weight can be evaluated there. -/
theorem integral_indicator_endpointWeight {W : PathLaw} (hW : is_two_sided_wiener₂ W)
    (s : ℝ) {U T : ℝ≥0} (hUT : U ≤ T) (lam : ℂ)
    {A : Set C(Icc (0 : ℝ) (U : ℝ), ℝ)} (hA : MeasurableSet A) :
    (∫ f, (window s U ⁻¹' A).indicator (endpointWeight s T lam) f
        ∂(W : Measure C(ℝ, ℝ))) =
      ∫ f, (window s U ⁻¹' A).indicator (endpointWeight s U lam) f
        ∂(W : Measure C(ℝ, ℝ)) := by
  by_cases h : U = T
  · subst T
    rfl
  let P := (W : Measure C(ℝ, ℝ))
  let E := window s U ⁻¹' A
  let X := E.indicator (endpointWeight s U lam)
  let Y := endpointWeight (s + U) (T - U) lam
  have hE : MeasurableSet E := (measurable_window s U) hA
  have hX : Integrable X P := (integrable_endpointWeight hW s U lam).indicator hE
  have hY : Integrable Y P := integrable_endpointWeight hW (s + U) (T - U) lam
  have hX_readout : (A.indicator (windowWeight U lam)) ∘ window s U = X := by
    funext f
    change A.indicator (windowWeight U lam) (window s U f) =
      (window s U ⁻¹' A).indicator (endpointWeight s U lam) f
    rw [← indicator_comp_right]
    rfl
  have hY_readout : windowWeight (T - U) lam ∘ window (s + U) (T - U) = Y :=
    funext (windowWeight_window (s + U) (T - U) lam)
  have hind : IndepFun X Y P := by
    rw [← hX_readout, ← hY_readout]
    exact (indepFun_adjacent_windows hW s U (T - U)).comp
      ((measurable_windowWeight U lam).indicator hA) (measurable_windowWeight (T - U) lam)
  have hsplit (f : C(ℝ, ℝ)) : E.indicator (endpointWeight s T lam) f = X f * Y f := by
    rw [show endpointWeight s T lam = fun b => endpointWeight s U lam b * Y b from
      funext (endpointWeight_split s hUT lam)]
    exact E.indicator_mul_left (endpointWeight s U lam) Y
  change (∫ f, E.indicator (endpointWeight s T lam) f ∂P) =
    ∫ f, E.indicator (endpointWeight s U lam) f ∂P
  rw [integral_indicator (f := endpointWeight s U lam) hE]
  calc
    (∫ f, E.indicator (endpointWeight s T lam) f ∂P) =
        ∫ f, X f * Y f ∂P := integral_congr_ae (Filter.Eventually.of_forall hsplit)
    _ = (∫ f, X f ∂P) * (∫ f, Y f ∂P) :=
      hind.integral_fun_mul_eq_mul_integral hX.aestronglyMeasurable hY.aestronglyMeasurable
    _ = ∫ f in E, endpointWeight s U lam f ∂P := by
      rw [integral_endpointWeight_eq_one hW, mul_one]
      exact integral_indicator hE

end KPZDirectedLandscape.Brownian
