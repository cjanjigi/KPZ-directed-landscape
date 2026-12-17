module

public import PathLaws.Frozen.BI.P16Ito.C12Function

@[expose] public section

namespace PathLaws

open Set
open scoped NNReal

structure ComplexC12Function (ι : Type*) [Fintype ι] (T : ℝ≥0) where
  re : C12Function ι T
  im : C12Function ι T

end PathLaws

end
