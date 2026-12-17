module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.ContinuousMap.Basic
public import Mathlib.Basic.NNReal.Defs

@[expose] public section

open scoped NNReal

namespace PathLaws

def brownianVectorEval {ι : Type*} (u : ℝ≥0)
    (w : ι → C(ℝ≥0, ℝ)) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 (fun i => w i u)

end PathLaws

end
