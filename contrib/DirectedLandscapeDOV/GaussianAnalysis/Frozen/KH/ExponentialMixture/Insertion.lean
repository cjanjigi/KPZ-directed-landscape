module

public import GaussianAnalysis.Frozen.KH.ExponentialMixture.Density
public import GaussianAnalysis.Frozen.KH.ExponentialMixture.Family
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

noncomputable def insertion {T : Type*} [MeasurableSpace T] {ν : Measure T} (K : Family ν) (b : ℝ)
    (f : {f : T → ℝ // Integrable (fun t => f t * density K b t) ν}) : ℝ :=
  ∫ t, f.val t * density K b t ∂ν

end GaussianAnalysis.ExponentialMixture

end
