module

public import KPZDirectedLandscape.Airy.Unitary.CubicPhase
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Multiplication by the Airy phase on L²

The multiplier is represented by pointwise multiplication almost everywhere.
Its norm and linearity are proved on the almost-everywhere quotient.
-/

public section

open Filter MeasureTheory Set
open scoped BigOperators ENNReal Topology

namespace KPZDirectedLandscape.Airy

local notation "AiryL2" => Lp ℂ 2 (volume : Measure ℝ)

private theorem norm_airyPhase_mul (ξ : ℝ) (z : ℂ) : ‖airyPhase ξ * z‖ = ‖z‖ := by
  rw [norm_mul, norm_airyPhase, one_mul]

private theorem memLp_airyPhase_mul (g : AiryL2) :
    MemLp (fun ξ => airyPhase ξ * g ξ) 2 volume :=
  (Lp.memLp g).of_le
    (continuous_airyPhase.aestronglyMeasurable.mul (Lp.aestronglyMeasurable g))
    (ae_of_all _ fun ξ => (norm_airyPhase_mul ξ (g ξ)).le)

private noncomputable def phaseMul (g : AiryL2) : AiryL2 :=
  (memLp_airyPhase_mul g).toLp (fun ξ => airyPhase ξ * g ξ)

private theorem coeFn_phaseMul (g : AiryL2) :
    ⇑(phaseMul g) =ᵐ[volume] fun ξ => airyPhase ξ * g ξ :=
  (memLp_airyPhase_mul g).coeFn_toLp

private theorem phaseMul_add (f g : AiryL2) : phaseMul (f + g) = phaseMul f + phaseMul g := by
  apply Lp.ext
  filter_upwards [coeFn_phaseMul (f + g), coeFn_phaseMul f, coeFn_phaseMul g,
    Lp.coeFn_add f g, Lp.coeFn_add (phaseMul f) (phaseMul g)] with ξ hfg hf hg hAdd hAddMul
  change (f + g) ξ = f ξ + g ξ at hAdd
  change (phaseMul f + phaseMul g) ξ = phaseMul f ξ + phaseMul g ξ at hAddMul
  rw [hfg, hAddMul, hf, hg, hAdd, mul_add]

private theorem phaseMul_smul (c : ℂ) (g : AiryL2) : phaseMul (c • g) = c • phaseMul g := by
  apply Lp.ext
  filter_upwards [coeFn_phaseMul (c • g), coeFn_phaseMul g, Lp.coeFn_smul c g,
    Lp.coeFn_smul c (phaseMul g)] with ξ hcg hg hSmul hSmulMul
  change (c • g) ξ = c * g ξ at hSmul
  change (c • phaseMul g) ξ = c * phaseMul g ξ at hSmulMul
  rw [hcg, hSmulMul, hg, hSmul, mul_left_comm]

private theorem norm_phaseMul (g : AiryL2) : ‖phaseMul g‖ = ‖g‖ := by
  unfold phaseMul
  rw [Lp.norm_toLp, Lp.norm_def g]
  exact congrArg ENNReal.toReal (eLpNorm_congr_norm_ae
    (memLp_airyPhase_mul g).aestronglyMeasurable (Lp.aestronglyMeasurable g)
    (ae_of_all _ fun ξ => norm_airyPhase_mul ξ (g ξ)))

/-- Multiplication by the cubic Airy phase is a complex-linear isometry on L². -/
noncomputable def airyPhaseMultiplier : AiryL2 →ₗᵢ[ℂ] AiryL2 where
  toFun := phaseMul
  map_add' := phaseMul_add
  map_smul' := phaseMul_smul
  norm_map' := norm_phaseMul

theorem coeFn_airyPhaseMultiplier (g : AiryL2) :
    ⇑(airyPhaseMultiplier g) =ᵐ[volume] fun ξ => airyPhase ξ * g ξ :=
  coeFn_phaseMul g

end KPZDirectedLandscape.Airy
