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

namespace GaussianAnalysis.ExponentialMixture

noncomputable def mixture_domain {T : Type*} [MeasurableSpace T] (ν : Measure T) (k : T → ℝ) : Prop :=
  ∀ b : ℝ, Integrable (fun t => Real.exp (b * k t)) ν ∧
    0 < ∫ t, Real.exp (b * k t) ∂ν

end GaussianAnalysis.ExponentialMixture

end
