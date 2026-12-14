module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import KPZDirectedLandscape.Frozen.Defs.MqrCdf
public import KPZDirectedLandscape.TASEP.Pack.Wedge
import KPZDirectedLandscape.KPZFixedPoint.Order.FiniteWedgeBounds
import KPZDirectedLandscape.KPZFixedPoint.WeakLaw.SectionLaw
import KPZDirectedLandscape.KPZFixedPoint.WeakLaw.UniqueLaw

/-! The finite-array MQR law and its threshold sections from finite-wedge CDF order. -/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace KPZDirectedLandscape.KPZFixedPoint

theorem existsUnique_mqrCdf_law {m : ℕ} (h : FiniteWedge) (r : TASEP.Positive)
    (ξ : Fin m → ℝ) (hξ : StrictMono ξ) :
    ∃! μ : ProbabilityMeasure (Fin m → ℝ), ∀ b : Fin m → ℝ,
      (μ : Measure (Fin m → ℝ)).real (Iic b) = mqrCdf h r ξ hξ b :=
  existsUnique_mqrCdf_law_of_inputs @mqrCdf_le_of_wedgeValue_le h r ξ hξ

theorem mqrCdf_threshold_section {m : ℕ} (h : FiniteWedge) (r : TASEP.Positive)
    (ξ : Fin m → ℝ) (hξ : StrictMono ξ) (b : Fin m → ℝ) (i : Fin m) :
    ∃ ν : Measure ℝ, ν univ ≤ 1 ∧
      ∀ a : ℝ, ν.real (Iic a) = mqrCdf h r ξ hξ (Function.update b i a) :=
  mqrCdf_threshold_section_of_inputs @mqrCdf_le_of_wedgeValue_le h r ξ hξ b i

end KPZDirectedLandscape.KPZFixedPoint
