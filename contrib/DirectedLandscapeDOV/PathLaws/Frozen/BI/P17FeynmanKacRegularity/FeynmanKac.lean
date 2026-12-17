module

public import PathLaws.Frozen.BI.P17FeynmanKacRegularity.FeynmanKacWeight
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap

@[expose] public section

namespace PathLaws

open MeasureTheory Set
open scoped NNReal ENNReal

noncomputable def feynmanKac {ι : Type*} [Fintype ι]
    (μ : Measure (ι → C(ℝ≥0, ℝ))) (D : SmoothFeynmanKacData ι)
    (q : ℝ≥0) (x : EuclideanSpace ℝ ι) : ℝ≥0∞ :=
  ∫⁻ w, ENNReal.ofReal (feynmanKacWeight D q x w) ∂μ

end PathLaws

end
