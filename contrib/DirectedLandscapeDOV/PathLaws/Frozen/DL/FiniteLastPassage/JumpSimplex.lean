module

public import PathLaws.Frozen.DL.FiniteLastPassage.TimeInterval
public import PathLaws.Frozen.KH.SemiDiscreteKernel.Simplex

@[expose] public section

namespace PathLaws.DL

abbrev jumpSimplex (k : ℕ) (xy : TimeInterval) : Set (Fin k → ℝ) :=
  PathLaws.Polymer.SemiDiscrete.simplex k xy.val.1 xy.val.2

end PathLaws.DL

end
