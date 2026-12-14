module

public import KPZDirectedLandscape.Frozen.Defs.MqrExtendedKernel
public import KPZDirectedLandscape.KPZFixedPoint.UpperKernel.BothHit

/-! The unit-time kernel at one observation, with the three middle-height terms bounded absolutely. -/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace KPZDirectedLandscape.KPZFixedPoint

private theorem upperKernel_mixed_mass {H : ℝ → ℝ} (hH : Measurable H)
    {A c v : ℝ} (hA : 0 ≤ A)
    (hfree : ∀ z, ‖airyKernel ⟨1, zero_lt_one⟩ 0 z v‖ ≤ A * Real.exp (z - v))
    (hweight : Integrable (fun z => Real.exp z * ‖H z‖))
    (hmass : (∫ z, Real.exp z * ‖H z‖) ≤ c) :
    Integrable (fun z => H z * airyKernel ⟨1, zero_lt_one⟩ 0 z v) ∧
      (∫ z, ‖H z * airyKernel ⟨1, zero_lt_one⟩ 0 z v‖) ≤ A * Real.exp (-v) * c := by
  let d := A * Real.exp (-v)
  have hd : 0 ≤ d := by dsimp [d]; positivity
  obtain ⟨hi, hb⟩ := upperKernel_integral_norm_le
    (hH.mul (measurable_mqrAiryKernel ⟨1, zero_lt_one⟩ 0 v)) (hweight.const_mul d)
    (fun z => by
      change ‖H z * airyKernel ⟨1, zero_lt_one⟩ 0 z v‖ ≤ d * (Real.exp z * ‖H z‖)
      rw [norm_mul]
      refine (mul_le_mul_of_nonneg_left (hfree z) (norm_nonneg _)).trans_eq ?_
      dsimp only [d]
      rw [sub_eq_add_neg, Real.exp_add]
      ring)
  refine ⟨hi, hb.trans ?_⟩
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left hmass hd

theorem norm_mqrExtendedKernel_one_le_exp_of_inputs
    (h_airyKernel_unit_neg_eq : ∀ τ Z u : ℝ,
      airyKernel ⟨1, zero_lt_one⟩ (-τ) Z u =
        Real.exp (-(2 * τ ^ 3 / 3) + τ * (Z - u)) *
          airyKernel ⟨1, zero_lt_one⟩ 0 0 (u - Z + τ ^ 2))
    (h_norm_airyKernel_unit_zero_le : ∃ C : ℝ, 0 ≤ C ∧ ∀ z v : ℝ,
      ‖airyKernel ⟨1, zero_lt_one⟩ 0 z v‖ ≤ C * Real.exp (z - v))
    (L : ℝ) (hL : 0 ≤ L) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (h : FiniteWedge),
      (∀ y : h.sites, h.height y ≤ L * |(y : ℝ)|) →
      ∀ u v : ℝ, 0 ≤ u → 0 ≤ v →
        ‖mqrExtendedKernel h ⟨1, zero_lt_one⟩ (fun _ : Fin 1 => 0)
          (fun _ _ hij => (hij.ne (Subsingleton.elim _ _)).elim) (0, u) (0, v)‖ ≤
          C * Real.exp (-(u + v)) := by
  obtain ⟨C, hC, hhit⟩ := norm_hittingAiryKernel_unit_affine_le_of_inputs
    h_airyKernel_unit_neg_eq h_norm_airyKernel_unit_zero_le L hL
  obtain ⟨A, hA, hfree⟩ := h_norm_airyKernel_unit_zero_le
  refine ⟨2 * A * C + 2 * C ^ 2, by positivity, ?_⟩
  intro h hh u v hu hv
  let Hl (z : ℝ) := hittingAiryKernel h true ⟨1, zero_lt_one⟩ 0 z u
  let Hr (z : ℝ) := hittingAiryKernel h false ⟨1, zero_lt_one⟩ 0 z v
  let S (v z : ℝ) := airyKernel ⟨1, zero_lt_one⟩ 0 z v
  have hml : Measurable Hl := measurable_mqrHittingAiryKernel h true ⟨1, zero_lt_one⟩ 0 u
  have hmr : Measurable Hr := measurable_mqrHittingAiryKernel h false ⟨1, zero_lt_one⟩ 0 v
  obtain ⟨hpl, hwl, hbl⟩ := hhit h hh true u hu
  obtain ⟨hpr, hwr, hbr⟩ := hhit h hh false v hv
  have hcl : 0 ≤ C * Real.exp (-u) := by positivity
  have hcr : 0 ≤ C * Real.exp (-v) := by positivity
  obtain ⟨hil, hleft⟩ := upperKernel_mixed_mass hml hA (fun z => hfree z v) hwl hbl
  obtain ⟨hir, hright⟩ := upperKernel_mixed_mass hmr hA (fun z => hfree z u) hwr hbr
  have hunif (z : ℝ) : ‖Hr z‖ ≤ C * Real.exp (-v) := by
    refine (hpr z).trans ?_
    have hb := mul_le_mul_of_nonneg_left (min_le_left (1 : ℝ) (Real.exp z)) hcr
    rwa [mul_one] at hb
  obtain ⟨hib, hboth⟩ := upperKernel_bothHit_mass hml hmr hcl hcr hpl hwl hbl hunif
  have he :
      mqrExtendedKernel h ⟨1, zero_lt_one⟩ (fun _ : Fin 1 => 0)
        (fun _ _ hij => (hij.ne (Subsingleton.elim _ _)).elim) (0, u) (0, v) =
      (∫ z, Hl z * S v z) + (∫ z, Hr z * S u z) - (∫ z, Hl z * Hr z) := by
    simp only [mqrExtendedKernel, orderedHeat, lt_irrefl, dite_false, sub_zero, mqrHeightIntegrand,
      neg_zero]
    change (∫ z, Hl z * S v z + S u z * Hr z - Hl z * Hr z) = _
    simp_rw [mul_comm (S u _) (Hr _)]
    have hsum : Integrable (fun z => Hl z * S v z + Hr z * S u z) := hil.add hir
    rw [integral_sub hsum hib]
    congr 1
    exact integral_add hil hir
  rw [he]
  calc
    _ ≤ ‖∫ z, Hl z * S v z‖ + ‖∫ z, Hr z * S u z‖ + ‖∫ z, Hl z * Hr z‖ :=
      (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ (A * Real.exp (-v) * (C * Real.exp (-u))) +
        (A * Real.exp (-u) * (C * Real.exp (-v))) +
        (C * Real.exp (-v) * (2 * (C * Real.exp (-u)))) :=
      add_le_add (add_le_add ((norm_integral_le_integral_norm _).trans hleft)
        ((norm_integral_le_integral_norm _).trans hright))
        ((norm_integral_le_integral_norm _).trans hboth)
    _ = _ := by
      rw [neg_add, Real.exp_add]
      ring

end KPZDirectedLandscape.KPZFixedPoint
