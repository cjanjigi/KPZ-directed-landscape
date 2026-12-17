module

public import Mathlib
public import PathLaws.Frozen.KM.OCYEnsemble.InputPaths
public import PathLaws.Frozen.KH.SemiDiscreteKernel.Environment

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ContDiff

namespace PathLaws.Polymer.OCY

def reversedRows (N : ℕ) (B : PathLaws.Polymer.SemiDiscrete.Environment) : InputPaths N :=
  fun i => ⟨fun t => B ((N : ℤ) - (i.1 : ℤ)) t, by fun_prop⟩

end PathLaws.Polymer.OCY

end
