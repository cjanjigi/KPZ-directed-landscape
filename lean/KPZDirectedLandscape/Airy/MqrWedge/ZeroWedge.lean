module

public import KPZDirectedLandscape.Airy.MqrWedge.Admissibility
import KPZDirectedLandscape.Airy.MqrFree.ZeroSpaceScale

/-!
The positive-time free Airy scaling supplies the remaining input for the
zero-wedge Gram reduction and Fredholm admissibility.
-/

public section

open Filter MeasureTheory Set
open scoped BigOperators ENNReal Topology

namespace KPZDirectedLandscape.Airy

theorem integrableOn_freeAiry_zeroSpace_mul (r : Ioi (0 : ℝ)) (v w : ℝ) :
    IntegrableOn (fun z => airyKernel r 0 z v * airyKernel r 0 z w) (Iic (0 : ℝ)) :=
  integrableOn_freeAiry_zeroSpace_mul_of_inputs freeAiry_zeroSpace_eq r v w

theorem mqrExtendedKernel_zeroWedge (r : Ioi (0 : ℝ)) (v w : ℝ) :
    mqrExtendedKernel zeroWedge r (fun _ : Fin 1 => 0)
        strictMono_zeroObservation (0, v) (0, w) =
      r.val ^ (-(1 / 3) : ℝ) *
        airyGramKernel (r.val ^ (-(1 / 3) : ℝ) * v) (r.val ^ (-(1 / 3) : ℝ) * w) :=
  mqrExtendedKernel_zeroWedge_of_inputs freeAiry_zeroSpace_eq r v w

theorem isAdmissible_mqrExtendedKernel_zeroWedge (r : Ioi (0 : ℝ)) (b : ℝ) :
    letI : SigmaFinite (fredholmMeasure (fun _ : Fin 1 => b)) :=
      Fredholm.sigmaFinite_fredholmMeasure (fun _ : Fin 1 => b)
    Fredholm.IsAdmissible (fredholmMeasure (fun _ : Fin 1 => b))
      (fun v w => mqrExtendedKernel zeroWedge r (fun _ : Fin 1 => 0)
        strictMono_zeroObservation v w) :=
  isAdmissible_mqrExtendedKernel_zeroWedge_of_inputs freeAiry_zeroSpace_eq r b

end KPZDirectedLandscape.Airy
