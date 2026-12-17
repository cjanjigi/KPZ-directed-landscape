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

namespace GaussianAnalysis.GaussianSobolev

structure Cylinder (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] where
  dimension : ℕ
  directions : Fin dimension → H
  test : (Fin dimension → ℝ) → ℝ
  smooth : ContDiff ℝ ∞ test
  compact : HasCompactSupport test

end GaussianAnalysis.GaussianSobolev

end
