module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Calculus.ContDiff.Basic

@[expose] public section

namespace PathLaws

open Set
open scoped NNReal

def IsSpatialC2 {ι : Type*} [Fintype ι] {T : ℝ≥0}
    (F : Set.Iic T → EuclideanSpace ℝ ι → ℝ) : Prop :=
  (∀ u, ContDiff ℝ 2 (F u)) ∧
  Continuous (fun z : Set.Iic T × EuclideanSpace ℝ ι =>
    fderiv ℝ (fderiv ℝ (F z.1)) z.2)

end PathLaws

end
