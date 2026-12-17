module

public import Mathlib.Basic.Real.Basic

@[expose] public section

namespace PathLaws

noncomputable def twoSidedBrownianCovariance (x y : ℝ) : ℝ :=
  (|x| + |y| - |x - y|) / 2

end PathLaws

end
