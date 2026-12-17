module

public import Mathlib.Data.Fin.Basic
public import Mathlib.Basic.Real.Basic

@[expose] public section

namespace PathLaws.DL.Draft

abbrev DirectedLandscapeDomain := {u : Fin 4 → ℝ // u 2 < u 3}

end PathLaws.DL.Draft

end
