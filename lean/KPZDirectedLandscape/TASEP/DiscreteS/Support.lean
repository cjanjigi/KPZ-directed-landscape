module

public import KPZDirectedLandscape.TASEP.DiscreteS.Defs
import KPZDirectedLandscape.TASEP.PsiR.Coefficients

/-! The free discrete factor's spatial cutoff before composition with a hitting kernel. -/

public section

open Set Filter
open scoped BigOperators Classical Topology

namespace KPZDirectedLandscape.TASEP

theorem discreteS_eq_zero_of_lt (t : ℝ) (n : ℕ+) (x z : ℤ) (h : z + n.val < x) :
    discreteS t n x z = 0 := by
  rw [discreteS, psiMode_eq_zero_of_lt t n.val x z h, mul_zero]

end KPZDirectedLandscape.TASEP
