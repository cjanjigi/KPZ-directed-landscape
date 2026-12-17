module

public import Mathlib.Topology.Instances.Real.Lemmas

@[expose] public section

open Set

namespace PathLaws.Polymer.SemiDiscrete

def simplex (d : ℕ) (x y : ℝ) : Set (Fin d → ℝ) :=
  Set.Icc (fun _ => x) (fun _ => y) ∩ {w | Monotone w}

end PathLaws.Polymer.SemiDiscrete

end
