module

public import KPZDirectedLandscape.Airy.Admissible.AiryFredholm
public import KPZDirectedLandscape.Airy.MqrWedge.ZeroWedge
public import KPZDirectedLandscape.Frozen.Defs.FredholmTerm
public import KPZDirectedLandscape.Frozen.Defs.MqrCdf
import KPZDirectedLandscape.Airy.MqrScale.CdfScale

/-!
The one-point zero-wedge Fredholm terms and CDF at the unit-time Airy threshold.
-/

public section

open Filter MeasureTheory Set
open scoped BigOperators ENNReal Topology

namespace KPZDirectedLandscape.Airy

/-- Each zero-wedge Fredholm term equals the corresponding unit-scale Airy term. -/
theorem fredholmTerm_zeroWedge_eq_airyTerm (r : Ioi (0 : ℝ)) (b : ℝ) (n : ℕ) :
    fredholmTerm (fun _ : Fin 1 => b)
        (mqrExtendedKernel zeroWedge r (fun _ : Fin 1 => 0) strictMono_zeroObservation) n
        (by
          let : SigmaFinite (fredholmMeasure (fun _ : Fin 1 => b)) :=
            Fredholm.sigmaFinite_fredholmMeasure (fun _ : Fin 1 => b)
          exact (isAdmissible_mqrExtendedKernel_zeroWedge r b).integrable_minor n) =
      Fredholm.term (airyFredholmKernel (b * r.val ^ (-(1 / 3) : ℝ))) n :=
  fredholmTerm_zeroWedge_eq_airyTerm_of_inputs mqrExtendedKernel_zeroWedge
    isAdmissible_mqrExtendedKernel_zeroWedge r b n

/-- The zero-wedge MQR CDF equals the GUE Tracy–Widom CDF at the rescaled threshold. -/
theorem mqrCdf_zeroWedge_eq_tracyWidomGUE (r : Ioi (0 : ℝ)) (b : ℝ) :
    mqrCdf zeroWedge r (fun _ : Fin 1 => 0)
        strictMono_zeroObservation (fun _ => b) =
      tracyWidomGUE (b * r.val ^ (-(1 / 3) : ℝ)) :=
  mqrCdf_zeroWedge_eq_tracyWidomGUE_of_inputs mqrExtendedKernel_zeroWedge
    isAdmissible_mqrExtendedKernel_zeroWedge r b

end KPZDirectedLandscape.Airy
