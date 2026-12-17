module

public import GaussianAnalysis.Frozen.KH.ExponentialMixture.BoundedKernel
public import GaussianAnalysis.Frozen.KH.ExponentialMixture.MixtureDomain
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

namespace GaussianAnalysis.ExponentialMixture

abbrev Family {T : Type*} [MeasurableSpace T] (ν : Measure T) :=
  {k : BoundedKernel T // mixture_domain ν k.val}

end GaussianAnalysis.ExponentialMixture

end
