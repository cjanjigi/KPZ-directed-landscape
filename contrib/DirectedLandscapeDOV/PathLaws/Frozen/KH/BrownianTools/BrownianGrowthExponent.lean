module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

open Set
universe u v

namespace PathLaws

abbrev BrownianGrowthExponent := Ioo (1 / 2 : ℝ) 1

end PathLaws

end
