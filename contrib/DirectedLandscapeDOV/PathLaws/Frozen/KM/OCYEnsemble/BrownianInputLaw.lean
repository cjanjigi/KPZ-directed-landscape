module

public import Mathlib
public import PathLaws.Frozen.KM.OCYEnsemble.InputPaths

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ContDiff

namespace PathLaws.Polymer.OCY

noncomputable def brownianInputLaw (N : ℕ) (W : ProbabilityMeasure C(ℝ≥0, ℝ)) :
    Measure (InputPaths N) := Measure.pi fun _ : Fin (N + 1) => (W : Measure C(ℝ≥0, ℝ))

end PathLaws.Polymer.OCY

end
