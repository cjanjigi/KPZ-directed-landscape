module

public import PathLaws.Frozen.BI.P15QuadraticSums.SpatialHessian

@[expose] public section

namespace PathLaws

open Set
open scoped NNReal

noncomputable def spatialTaylorRemainder {ι : Type*} [Fintype ι] {T : ℝ≥0}
    (F : {F : Set.Iic T → EuclideanSpace ℝ ι → ℝ // IsSpatialC2 F})
    (u : Set.Iic T) (x h : EuclideanSpace ℝ ι) : ℝ :=
  F.1 u (x + h) - F.1 u x - fderiv ℝ (F.1 u) x h -
    (1 / 2 : ℝ) * spatialHessian F u x h h

end PathLaws

end
