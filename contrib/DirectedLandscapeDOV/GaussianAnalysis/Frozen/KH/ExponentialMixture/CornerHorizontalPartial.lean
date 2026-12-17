module

public import GaussianAnalysis.Frozen.KH.ExponentialMixture.CornerTest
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

noncomputable def cornerHorizontalPartial {p m : ℕ} (f : CornerTest p m)
    (j : Fin m) (z : ((Fin p → ℝ) × (Fin m → ℝ)) × ℝ) : ℝ :=
  fderiv ℝ f.val z ((0, Pi.single j 1), 0)

end GaussianAnalysis

end
