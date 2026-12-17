module

public import GaussianAnalysis.Frozen.BI.A1Mollifier.RealMollifier
public import GaussianAnalysis.Mollifier.Real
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

namespace GaussianAnalysis.OneJumpLocalization

noncomputable def spatialProfile (φ : RealMollifier) (ε : {r : ℝ // 0 < r})
    (x : ℝ) (i : Fin 2) (t z : ℝ) : ℝ :=
  if i = 0 then φ.rescale ε (x + t - z) - φ.rescale ε (x - z)
  else φ.rescale ε (x + t - z)

end GaussianAnalysis.OneJumpLocalization

end
