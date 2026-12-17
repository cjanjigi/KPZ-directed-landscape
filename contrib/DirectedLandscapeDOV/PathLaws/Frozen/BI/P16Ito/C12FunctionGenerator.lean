module

public import PathLaws.Frozen.BI.P16Ito.C12Function
public import PathLaws.Frozen.BI.P15QuadraticSums.SpatialHessian

@[expose] public section

namespace PathLaws

open Set
open scoped NNReal

noncomputable def C12Function.generator {ι : Type*} [Fintype ι] [DecidableEq ι]
    {T : ℝ≥0} (F : C12Function ι T) (a : Matrix ι ι ℝ)
    (u : Set.Iic T) (x : EuclideanSpace ℝ ι) : ℝ :=
  F.timeDeriv (u.1 : ℝ) x + (1 / 2 : ℝ) *
    ∑ i, ∑ j, a i j * spatialHessian
      ⟨fun v : Set.Iic T => F.toFun (v.1 : ℝ), F.spatialC2⟩ u x
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)

end PathLaws

end
