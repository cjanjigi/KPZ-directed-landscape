module

public import KPZDirectedLandscape.Frozen.Defs.MqrExtendedKernel
import KPZDirectedLandscape.KPZFixedPoint.AiryUnit.UnitBound
import KPZDirectedLandscape.KPZFixedPoint.AiryUnit.VerticalLine
import KPZDirectedLandscape.KPZFixedPoint.UpperKernel.AnchorWeights
import KPZDirectedLandscape.KPZFixedPoint.UpperKernel.KernelEnvelope

/-! Unit-time bounds over finite wedges below an affine envelope. -/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace KPZDirectedLandscape.KPZFixedPoint

theorem norm_hittingAiryKernel_unit_affine_le (L : ℝ) (hL : 0 ≤ L) :
         ∃ C : ℝ, 0 ≤ C ∧ ∀ (h : FiniteWedge),
           (∀ y : h.sites, h.height y ≤ L * |y.val|) →
           ∀ (left : Bool) (u : ℝ), 0 ≤ u →
           (∀ z : ℝ, ‖hittingAiryKernel h left ⟨1, zero_lt_one⟩ 0 z u‖ ≤
             C * Real.exp (-u) * min 1 (Real.exp z)) ∧
           Integrable (fun z => Real.exp z * ‖hittingAiryKernel h left ⟨1, zero_lt_one⟩ 0 z u‖) ∧
           (∫ z, Real.exp z * ‖hittingAiryKernel h left ⟨1, zero_lt_one⟩ 0 z u‖) ≤
             C * Real.exp (-u) :=
  norm_hittingAiryKernel_unit_affine_le_of_inputs airyKernel_unit_neg_eq
    norm_airyKernel_unit_zero_le L hL

theorem norm_mqrExtendedKernel_one_le_exp (L : ℝ) (hL : 0 ≤ L) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (h : FiniteWedge),
      (∀ y : h.sites, h.height y ≤ L * |(y : ℝ)|) →
      ∀ u v : ℝ, 0 ≤ u → 0 ≤ v →
        ‖mqrExtendedKernel h ⟨1, zero_lt_one⟩ (fun _ : Fin 1 => 0)
          (fun _ _ hij => (hij.ne (Subsingleton.elim _ _)).elim) (0, u) (0, v)‖ ≤
          C * Real.exp (-(u + v)) :=
  norm_mqrExtendedKernel_one_le_exp_of_inputs airyKernel_unit_neg_eq
    norm_airyKernel_unit_zero_le L hL

end KPZDirectedLandscape.KPZFixedPoint
