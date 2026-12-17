module

public import PathLaws.Frozen.BI.P17FeynmanKacRegularity.SmoothFeynmanKacData
public import PathLaws.Frozen.BI.P1VectorFiltration.BrownianVectorEval
public import PathLaws.Frozen.BI.P7OccupationExponential.OccupationTimeMeasure
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp

@[expose] public section

namespace PathLaws

open MeasureTheory Set
open scoped NNReal ENNReal

noncomputable def feynmanKacWeight {ι : Type*} [Fintype ι]
    (D : SmoothFeynmanKacData ι) (q : ℝ≥0) (x : EuclideanSpace ℝ ι)
    (w : ι → C(ℝ≥0, ℝ)) : ℝ :=
  Real.exp ((∫ u : Iic q, D.potential (x + brownianVectorEval u.1 w)
    ∂occupationTimeMeasure q) + D.terminalLog (x + brownianVectorEval q w))

end PathLaws

end
