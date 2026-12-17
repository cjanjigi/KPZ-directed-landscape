module

public import Mathlib.Basic.Real.Basic

@[expose] public section


namespace PathLaws.Queues

def increment (f : ℝ → ℝ) (x y : ℝ) : ℝ := f y - f x

end PathLaws.Queues

end
