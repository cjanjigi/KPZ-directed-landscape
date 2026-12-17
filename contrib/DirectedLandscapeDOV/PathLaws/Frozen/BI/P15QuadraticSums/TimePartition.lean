module

public import Mathlib.Topology.Instances.NNReal.Lemmas

@[expose] public section

namespace PathLaws

open Set
open scoped NNReal

structure TimePartition (T : ℝ≥0) where
  count : ℕ
  point : Fin (count + 1) → Set.Iic T
  monotone_point : Monotone point
  first : point 0 = ⟨0, T.2⟩
  last : point (Fin.last count) = ⟨T, le_rfl⟩

end PathLaws

end
