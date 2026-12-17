module

public import PathLaws.Frozen.KH.Queues.Increment
public import Mathlib.Basic.Real.Basic

@[expose] public section


namespace PathLaws.Queues

def increment_le (f g : ℝ → ℝ) : Prop :=
  ∀ x y : ℝ, x < y → increment f x y ≤ increment g x y

end PathLaws.Queues

end
