module

public import PathLaws.Frozen.BI.P16Ito.C12FunctionGradient
public import PathLaws.Frozen.BI.P16Ito.C12FunctionGenerator

@[expose] public section

namespace PathLaws

open Set
open scoped NNReal

noncomputable def C12Function.productGenerator
    {ι : Type*} [Fintype ι] [DecidableEq ι] {T : ℝ≥0}
    (F G : C12Function ι T) (a : Matrix ι ι ℝ)
    (u : Set.Iic T) (x : EuclideanSpace ℝ ι) : ℝ :=
  F.toFun (u.1 : ℝ) x * G.generator a u x +
    G.toFun (u.1 : ℝ) x * F.generator a u x +
    ∑ i, ∑ j, a i j * F.gradient u x (EuclideanSpace.single i 1) *
      G.gradient u x (EuclideanSpace.single j 1)

end PathLaws

end
