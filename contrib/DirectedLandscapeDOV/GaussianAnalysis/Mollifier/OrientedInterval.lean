module

public import GaussianAnalysis.Frozen.BI.A1Mollifier.OrientedInterval

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! Oriented interval indicators in spatial L²; [BI-3.1], [BI-7.1]. -/

@[expose] public section
noncomputable section
open Set MeasureTheory
namespace GaussianAnalysis



/-- Every oriented interval indicator belongs to spatial `L²`; [BI-6.1], [BI-7.1]. -/
theorem orientedInterval_memLp_provider (y : ℝ) :
    MemLp (orientedInterval y) 2 volume := by
  -- Each finite interval indicator belongs to L², irrespective of its orientation.
  have hpos : MemLp ((Ioc 0 y).indicator (fun _ => (1 : ℝ))) 2 volume :=
    memLp_indicator_const 2 measurableSet_Ioc 1 (Or.inr measure_Ioc_lt_top.ne)
  have hneg : MemLp ((Ioc y 0).indicator (fun _ => (1 : ℝ))) 2 volume :=
    memLp_indicator_const 2 measurableSet_Ioc 1 (Or.inr measure_Ioc_lt_top.ne)
  -- Their signed difference is exactly the literal oriented interval.
  exact hpos.sub hneg

end GaussianAnalysis
