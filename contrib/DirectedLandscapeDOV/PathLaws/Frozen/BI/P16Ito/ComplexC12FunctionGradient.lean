module

public import PathLaws.Frozen.BI.P16Ito.ComplexC12Function
public import PathLaws.Frozen.BI.P16Ito.C12FunctionGradient
public import Mathlib.Analysis.CStarAlgebra.Classes

@[expose] public section

namespace PathLaws

open Set
open scoped NNReal

noncomputable def ComplexC12Function.gradient {ι : Type*} [Fintype ι] {T : ℝ≥0}
    (F : ComplexC12Function ι T) (u : Set.Iic T) (x : EuclideanSpace ℝ ι) :
    EuclideanSpace ℝ ι →L[ℝ] ℂ :=
  Complex.ofRealCLM.comp (F.re.gradient u x) +
    Complex.I • (Complex.ofRealCLM.comp (F.im.gradient u x))

end PathLaws

end
