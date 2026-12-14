module

public import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Ring

/-!
# Completing the unit-time Airy phase

Writing the original contour variable as the new variable plus the real
shift removes the quadratic term in MQR (3.10).
-/

public section


namespace KPZDirectedLandscape.KPZFixedPoint

/-- Translating the cubic phase by `-τ` leaves a real constant and an Airy phase. -/
theorem mqrAiryUnit_completed_phase (τ Z u : ℝ) (w : ℂ) :
    w ^ 3 / 3 + ((-τ : ℝ) : ℂ) * w ^ 2 + ((Z - u : ℝ) : ℂ) * w =
      ((-(2 * τ ^ 3 / 3) + τ * (Z - u) : ℝ) : ℂ) +
        ((w - (τ : ℂ)) ^ 3 / 3 - ((u - Z + τ ^ 2 : ℝ) : ℂ) * (w - (τ : ℂ))) := by
  push_cast
  ring

end KPZDirectedLandscape.KPZFixedPoint
