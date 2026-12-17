module

public import PathLaws.Frozen.BI.P16Ito.ComplexC12FunctionEval
public import PathLaws.Frozen.BI.P16Ito.ComplexC12FunctionGradient

@[expose] public section

namespace PathLaws

open Set
open scoped NNReal

noncomputable def ComplexC12Function.productGradient
    {ι : Type*} [Fintype ι] {T : ℝ≥0} (F G : ComplexC12Function ι T)
    (u : Set.Iic T) (x : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι →L[ℝ] ℂ :=
  F.eval u x • G.gradient u x + G.eval u x • F.gradient u x

end PathLaws

end
