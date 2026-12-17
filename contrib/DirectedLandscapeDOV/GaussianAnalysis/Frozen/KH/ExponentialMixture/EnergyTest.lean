module

public import GaussianAnalysis.Frozen.BI.A1Mollifier.RealMollifier
public import GaussianAnalysis.Frozen.KH.ExponentialMixture.Noise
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

noncomputable def energyTest (φ : RealMollifier) (ε : {r : ℝ // 0 < r})
    (x : ℝ) (k : Fin 2) (t : ℝ) : Noise :=
  if k = 0 then PiLp.single 2 0 (φ.intervalTest ε (x + t) - φ.intervalTest ε x) +
    PiLp.single 2 1 (φ.intervalTest ε (x + t)) else PiLp.single 2 1 (φ.intervalTest ε x)

end GaussianAnalysis.OneJumpLocalization

end
