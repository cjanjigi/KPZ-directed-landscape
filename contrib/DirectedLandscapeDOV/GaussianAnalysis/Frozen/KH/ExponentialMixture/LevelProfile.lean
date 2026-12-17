module

public import GaussianAnalysis.Frozen.BI.A1Mollifier.RealMollifier
public import GaussianAnalysis.Frozen.KH.ExponentialMixture.Profile
public import GaussianAnalysis.Frozen.KH.ExponentialMixture.Theta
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

noncomputable def levelProfile (φ : RealMollifier) (ε : {r : ℝ // 0 < r})
    (y : ℝ) (k i : Fin 2) (s z : ℝ) : ℝ :=
  if k = 0 then profile φ ε y i s z
  else if i = 1 then theta φ ε (y - z) - theta φ ε (-z) else 0

end GaussianAnalysis.OneJumpLocalization

end
