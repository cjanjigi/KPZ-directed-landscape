module

public import PathLaws.Frozen.BI.P16Ito.C12Function

@[expose] public section

namespace PathLaws

open Set
open scoped NNReal

noncomputable def C12Function.gradient {ι : Type*} [Fintype ι] {T : ℝ≥0}
    (F : C12Function ι T) (u : Set.Iic T) (x : EuclideanSpace ℝ ι) :
    EuclideanSpace ℝ ι →L[ℝ] ℝ :=
  fderiv ℝ (F.toFun (u.1 : ℝ)) x

end PathLaws

end
