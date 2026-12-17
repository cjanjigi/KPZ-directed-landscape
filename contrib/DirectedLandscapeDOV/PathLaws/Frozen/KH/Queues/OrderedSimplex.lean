module

public import Mathlib.Topology.Instances.Real.Lemmas

@[expose] public section


namespace PathLaws.Queues

def orderedSimplex (n : ℕ) (y : ℝ) : Set (Fin n → ℝ) :=
  {x | (∀ i : Fin n, x i < y) ∧ StrictAnti x}

end PathLaws.Queues

end
