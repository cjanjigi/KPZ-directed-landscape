module

public import KPZDirectedLandscape.TASEP.PsiR.Defs2
public import Mathlib.Data.PNat.Basic

/-! The free discrete factor of MQR (2.28), in the small-circle mode convention. -/

@[expose] public section

open Set Filter
open scoped BigOperators Classical Topology

namespace KPZDirectedLandscape.TASEP

noncomputable def discreteS (t : ℝ) (n : ℕ+) (x z : ℤ) : ℝ :=
  Real.exp (t / 2) * psiMode t (n.val : ℤ) x z

end KPZDirectedLandscape.TASEP
