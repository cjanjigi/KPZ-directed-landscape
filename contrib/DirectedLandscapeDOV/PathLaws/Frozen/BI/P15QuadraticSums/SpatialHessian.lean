module

public import PathLaws.Frozen.BI.P15QuadraticSums.IsSpatialC2

@[expose] public section

namespace PathLaws

open Set
open scoped NNReal

noncomputable def spatialHessian {ι : Type*} [Fintype ι] {T : ℝ≥0}
    (F : {F : Set.Iic T → EuclideanSpace ℝ ι → ℝ // IsSpatialC2 F})
    (u : Set.Iic T) (x : EuclideanSpace ℝ ι) :
    EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι →L[ℝ] ℝ :=
  fderiv ℝ (fderiv ℝ (F.1 u)) x

end PathLaws

end
