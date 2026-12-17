module

public import PathLaws.Frozen.BI.P15QuadraticSums.TimePartition
public import Mathlib.Data.Finset.Lattice.Fold

@[expose] public section

namespace PathLaws

open Set
open scoped NNReal

noncomputable def TimePartition.mesh {T : ℝ≥0} (p : TimePartition T) : ℝ≥0 :=
  Finset.univ.sup (fun k : Fin p.count =>
    (p.point k.succ).1 - (p.point k.castSucc).1)

end PathLaws

end
