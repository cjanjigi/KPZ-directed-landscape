module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Basic.NNReal.Defs

@[expose] public section

open scoped NNReal

namespace PathLaws

def brownianVectorFutureIncrements {Ω : Type*} {ι : Type*} {T : ℝ≥0}
    (B : Set.Iic T → Ω → EuclideanSpace ℝ ι) (s : Set.Iic T) :
    Ω → Set.Icc s.1 T → EuclideanSpace ℝ ι :=
  fun ω u => B ⟨u.1, u.2.2⟩ ω - B s ω

end PathLaws

end
