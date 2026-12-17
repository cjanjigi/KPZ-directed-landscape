module

public import Mathlib.Topology.Instances.NNReal.Lemmas

@[expose] public section

namespace PathLaws

open Set
open scoped NNReal

noncomputable def stoppedIntervalIntegrand
    {Ω : Type*} {T : ℝ≥0} (H : ℝ≥0 → Ω → ℝ)
    (σ τ : Ω → Set.Iic T) (v : ℝ≥0) (ω : Ω) : ℝ :=
  if (σ ω).1 < v ∧ v ≤ (τ ω).1 then H v ω else 0

end PathLaws

end
