module

public import PathLaws.Frozen.BI.P16Ito.ComplexC12Function
public import PathLaws.Frozen.BI.P16Ito.C12FunctionGenerator
public import Mathlib.Basic.Complex.Basic

@[expose] public section

namespace PathLaws

open Set
open scoped NNReal

noncomputable def ComplexC12Function.generator
    {ι : Type*} [Fintype ι] [DecidableEq ι] {T : ℝ≥0}
    (F : ComplexC12Function ι T) (a : Matrix ι ι ℝ)
    (u : Set.Iic T) (x : EuclideanSpace ℝ ι) : ℂ :=
  (F.re.generator a u x : ℂ) + Complex.I * (F.im.generator a u x : ℂ)

end PathLaws

end
