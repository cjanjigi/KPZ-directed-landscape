module

public import PathLaws.Frozen.DL.FiniteLastPassage.TimeInterval

@[expose] public section

namespace PathLaws.DL

def TimeInterval.rightOfSeam (xy : TimeInterval) (z : Set.Icc xy.val.1 xy.val.2) :
    TimeInterval :=
  ⟨(z.val, xy.val.2), z.property.2⟩

end PathLaws.DL

end
