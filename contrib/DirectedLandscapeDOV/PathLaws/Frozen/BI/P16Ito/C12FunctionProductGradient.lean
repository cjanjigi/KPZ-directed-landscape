module

public import PathLaws.Frozen.BI.P16Ito.C12FunctionGradient

@[expose] public section

namespace PathLaws

open Set
open scoped NNReal

noncomputable def C12Function.productGradient {ι : Type*} [Fintype ι] {T : ℝ≥0}
    (F G : C12Function ι T) (u : Set.Iic T) (x : EuclideanSpace ℝ ι) :
    EuclideanSpace ℝ ι →L[ℝ] ℝ :=
  F.toFun (u.1 : ℝ) x • G.gradient u x + G.toFun (u.1 : ℝ) x • F.gradient u x

end PathLaws

end
