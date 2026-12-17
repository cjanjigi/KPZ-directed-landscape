module

public import GaussianAnalysis.Frozen.KH.ExponentialMixture.CylinderGradient

public import GaussianAnalysis.Frozen.KH.ExponentialMixture.CylinderValue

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

noncomputable def has_malliavin_derivative
    {H Ω : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [MeasurableSpace Ω] (P : Measure Ω) (W : H → Ω → ℝ)
    (F : Ω → ℝ) (DF : Ω → H) : Prop :=
  MemLp F 2 P ∧ MemLp DF 2 P ∧ ∃ C : ℕ → Cylinder H,
    (∀ n, MemLp ((C n).value W) 2 P ∧ MemLp ((C n).gradient W) 2 P) ∧
      Tendsto (fun n => eLpNorm (fun sample => (C n).value W sample - F sample) 2 P)
        atTop (𝓝 0) ∧
      Tendsto (fun n => eLpNorm (fun sample => (C n).gradient W sample - DF sample) 2 P)
        atTop (𝓝 0)

end GaussianAnalysis.GaussianSobolev

end
