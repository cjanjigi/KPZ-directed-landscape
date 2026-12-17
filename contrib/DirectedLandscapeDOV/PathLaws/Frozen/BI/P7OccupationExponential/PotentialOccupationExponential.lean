module

public import PathLaws.Frozen.BI.P7OccupationExponential.PotentialOccupation
public import Mathlib.Analysis.SpecialFunctions.Log.ERealExp

@[expose] public section

open Set

open scoped NNReal ENNReal

namespace PathLaws

noncomputable def potentialOccupationExponential {E : Type*} {T : ℝ≥0}
    (α : ℝ≥0) (V : E → ℝ≥0) (X : Iic T → E) : ℝ≥0∞ :=
  EReal.exp (((α : ℝ≥0∞) * potentialOccupation V X).toEReal)

end PathLaws

end
