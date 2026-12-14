module

public import KPZDirectedLandscape.Frozen.Defs.MqrExtendedKernel
public import KPZDirectedLandscape.Frozen.Defs.FredholmMinorMeasure
public import KPZDirectedLandscape.Frozen.Defs.FredholmMinor
public import KPZDirectedLandscape.Frozen.Defs.FredholmTerm
public import KPZDirectedLandscape.Frozen.Defs.MqrCdf

/-! Supporting theorems for the Fredholm definitions. -/

public section

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal

namespace KPZDirectedLandscape

/-- The CDF as the series of certified terms (landscape.tex lines 685–705, MQR (A.1)). -/
theorem mqrCdf_eq_tsum_fredholmTerm {m : ℕ} (h : FiniteWedge) (r : Set.Ioi (0 : ℝ))
    (ξ : Fin m → ℝ) (hξ : StrictMono ξ) (b : Fin m → ℝ)
    (hmqr : ∀ k, Integrable (fredholmMinor (mqrExtendedKernel h r ξ hξ))
      (fredholmMinorMeasure b k)) :
    mqrCdf h r ξ hξ b = ∑' k, fredholmTerm b (mqrExtendedKernel h r ξ hξ) k (hmqr k) :=
  rfl

end KPZDirectedLandscape

end
