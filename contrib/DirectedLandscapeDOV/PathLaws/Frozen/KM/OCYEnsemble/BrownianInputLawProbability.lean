module

public import Mathlib
public import PathLaws.Frozen.KM.OCYEnsemble.BrownianInputLaw

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ContDiff

namespace PathLaws.Polymer.OCY

instance brownianInputLaw_probability (N : ℕ) (W : ProbabilityMeasure C(ℝ≥0, ℝ)) :
    IsProbabilityMeasure (brownianInputLaw N W) := by
  change IsProbabilityMeasure
    (Measure.pi fun _ : Fin (N + 1) => (W : Measure C(ℝ≥0, ℝ)))
  infer_instance

end PathLaws.Polymer.OCY

end
