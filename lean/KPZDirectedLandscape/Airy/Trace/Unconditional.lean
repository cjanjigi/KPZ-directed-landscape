module

public import KPZDirectedLandscape.Airy.Trace.Diagonal
import KPZDirectedLandscape.Airy.Trace.TraceLower
import KPZDirectedLandscape.Airy.Rays.ZeroValue

/-! The Airy trace is positive at zero and grows at least linearly to the left. -/

public section

namespace KPZDirectedLandscape.Airy

theorem airyTrace_zero_pos : 0 < airyTrace 0 :=
  airyTrace_zero_pos_of_inputs airyAi_zero_pos

theorem airyTrace_linear_lower : ∃ c : ℝ, 0 < c ∧
    ∀ s : ℝ, s ≤ 0 → c * (-s) ≤ airyTrace s :=
  airyTrace_linear_lower_of_inputs airyAi_zero_pos

end KPZDirectedLandscape.Airy
