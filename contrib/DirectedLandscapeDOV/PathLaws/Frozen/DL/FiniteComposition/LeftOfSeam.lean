module

public import PathLaws.Frozen.DL.FiniteLastPassage.TimeInterval

@[expose] public section

namespace PathLaws.DL

def TimeInterval.leftOfSeam (xy : TimeInterval) (z : Set.Icc xy.val.1 xy.val.2) :
    TimeInterval :=
  ⟨(xy.val.1, z.val), z.property.1⟩

end PathLaws.DL

end
