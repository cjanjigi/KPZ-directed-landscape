module

public import PathLaws.Frozen.BI.P16Ito.ComplexC12FunctionEval
public import PathLaws.Frozen.BI.P16Ito.ComplexC12FunctionGradient
public import PathLaws.Frozen.BI.P16Ito.ComplexC12FunctionGenerator

@[expose] public section

namespace PathLaws

open Set
open scoped NNReal

noncomputable def ComplexC12Function.productGenerator
    {ι : Type*} [Fintype ι] [DecidableEq ι] {T : ℝ≥0}
    (F G : ComplexC12Function ι T) (a : Matrix ι ι ℝ)
    (u : Set.Iic T) (x : EuclideanSpace ℝ ι) : ℂ :=
  F.eval u x * G.generator a u x + G.eval u x * F.generator a u x +
    ∑ i, ∑ j, (a i j : ℂ) * F.gradient u x (EuclideanSpace.single i 1) *
      G.gradient u x (EuclideanSpace.single j 1)

end PathLaws

end
