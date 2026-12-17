module

public import Mathlib.Topology.ContinuousMap.Basic
public import Mathlib.Topology.Instances.NNReal.Lemmas

@[expose] public section

open scoped NNReal

namespace PathLaws

def HasContinuousPaths {Ω : Type*} {E : Type*} [TopologicalSpace E] (X : ℝ≥0 → Ω → E) : Prop :=
  ∀ ω, Continuous (fun v => X v ω)

end PathLaws

end
