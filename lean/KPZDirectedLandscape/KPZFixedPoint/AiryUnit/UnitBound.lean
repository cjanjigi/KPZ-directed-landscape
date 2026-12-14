module

public import KPZDirectedLandscape.KPZFixedPoint.AiryUnit.VerticalLine
import KPZDirectedLandscape.Airy.Decay.FixedLine

/-!
# Unit-time free and hit factor bounds

The Airy majorant on the unit vertical line applies at all height differences.
At a hit, the affine envelope controls the remaining quadratic term.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace KPZDirectedLandscape.KPZFixedPoint

theorem norm_airyKernel_unit_zero_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z v : ℝ,
      ‖airyKernel ⟨1, zero_lt_one⟩ 0 z v‖ ≤ C * Real.exp (z - v) := by
  obtain ⟨C, hC, hAi⟩ := Airy.abs_airyAi_le_exp
  refine ⟨C, hC.le, fun z v => ?_⟩
  rw [airyKernel_unit_zero_eq_airyAi, Real.norm_eq_abs, ← neg_sub v z]
  exact hAi (v - z)

/-- The unit-time factor at a hit below the affine envelope of slope `L`. -/
theorem norm_airyKernel_unit_neg_le_of_hit :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (L τ Z u : ℝ), 0 ≤ τ → 0 ≤ u → Z ≤ L * τ →
      ‖airyKernel ⟨1, zero_lt_one⟩ (-τ) Z u‖ ≤
        C * Real.exp (-u) * Real.exp (-(2 * τ ^ 3 / 3) + (L - 1) * τ ^ 2) *
          Real.exp Z := by
  obtain ⟨C, hC, hfree⟩ := norm_airyKernel_unit_zero_le
  refine ⟨C, hC, fun L τ Z u hτ hu hZ => ?_⟩
  let A := -(2 * τ ^ 3 / 3) + τ * (Z - u)
  rw [airyKernel_unit_neg_eq, norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
  change Real.exp A * _ ≤ _
  calc
    _ ≤ Real.exp A * (C * Real.exp (0 - (u - Z + τ ^ 2))) :=
      mul_le_mul_of_nonneg_left (hfree 0 _) (Real.exp_pos _).le
    _ = C * Real.exp (A + (0 - (u - Z + τ ^ 2))) := by
      rw [Real.exp_add A (0 - (u - Z + τ ^ 2))]
      ring
    _ ≤ C * Real.exp (-u + (-(2 * τ ^ 3 / 3) + (L - 1) * τ ^ 2) + Z) := by
      apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hC
      have hh := mul_le_mul_of_nonneg_left (sub_le_self Z hu |>.trans hZ) hτ
      dsimp only [A]
      linarith only [hh]
    _ = _ := by
      rw [Real.exp_add, Real.exp_add]
      ring

end KPZDirectedLandscape.KPZFixedPoint
