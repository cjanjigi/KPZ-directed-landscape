module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Basic.NNReal.Defs

@[expose] public section

open scoped NNReal

namespace PathLaws

def brownianDisjointPairDifferences {Ω : Type*} {T : ℝ≥0}
    (B4 : Set.Iic T → Ω → EuclideanSpace ℝ (Fin 4)) :
    Set.Iic T → Ω → EuclideanSpace ℝ (Fin 2) :=
  fun u ω => WithLp.toLp 2
    ![B4 u ω 1 - B4 u ω 0, B4 u ω 3 - B4 u ω 2]

end PathLaws

end
