module

public import PathLaws.Frozen.DL.FiniteLastPassage.TimeInterval
public import Mathlib.Topology.Instances.Int
public import Mathlib.Topology.Order.Cadlag

@[expose] public section

namespace PathLaws.DL

def Path (k : ℕ) (ℓ : ℤ) (xy : TimeInterval) :=
  {π : Set.Icc xy.val.1 xy.val.2 → ℤ //
    Antitone π ∧ IsCadlag π ∧
      π ⟨xy.val.1, le_rfl, xy.property⟩ ≤ ℓ ∧
      π ⟨xy.val.2, xy.property, le_rfl⟩ = ℓ - (k : ℤ)}

end PathLaws.DL

end
