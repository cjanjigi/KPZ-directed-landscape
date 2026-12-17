module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section

open MeasureTheory Filter
open scoped Topology ENNReal ContDiff

namespace GaussianAnalysis

abbrev CornerTest (p m : ℕ) :=
  {f : ((Fin p → ℝ) × (Fin m → ℝ)) × ℝ → ℝ //
    ContDiff ℝ 1 f ∧ HasCompactSupport f ∧ tsupport f ⊆ {z | 0 < z.2}}

end GaussianAnalysis

end
