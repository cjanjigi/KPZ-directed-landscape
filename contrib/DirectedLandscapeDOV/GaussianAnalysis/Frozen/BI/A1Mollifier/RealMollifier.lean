module

public import Mathlib.Algebra.Group.EvenFunction
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

@[expose] public section

noncomputable section

open Set MeasureTheory
open scoped ContDiff

namespace GaussianAnalysis

structure RealMollifier where
  toFun : ℝ → ℝ
  radius : ℝ
  radius_pos : 0 < radius
  smooth : ContDiff ℝ ∞ toFun
  even : Function.Even toFun
  nonneg : ∀ x, 0 ≤ toFun x
  support_subset : tsupport toFun ⊆ Icc (-radius) radius
  integrable : Integrable toFun
  integral_eq_one : ∫ x, toFun x = 1

end GaussianAnalysis

end
