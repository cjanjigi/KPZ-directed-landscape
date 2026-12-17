module

public import GaussianAnalysis.Frozen.KH.ExponentialMixture.Cylinder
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

namespace GaussianAnalysis.GaussianSobolev

noncomputable def Cylinder.gradient
    {H Ω : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] (C : Cylinder H) (W : H → Ω → ℝ) (sample : Ω) : H :=
  ∑ i, (fderiv ℝ C.test (fun j => W (C.directions j) sample) (Pi.single i 1)) •
    C.directions i

end GaussianAnalysis.GaussianSobolev

end
