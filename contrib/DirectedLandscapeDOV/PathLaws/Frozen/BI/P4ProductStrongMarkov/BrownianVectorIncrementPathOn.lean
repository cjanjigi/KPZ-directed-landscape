module

public import PathLaws.Frozen.Markov.BrownianIncrementPath

@[expose] public section

open scoped NNReal

namespace PathLaws

def brownianVectorIncrementPathOn {ι : Type*} (L r : ℝ≥0) (w : ι → C(ℝ≥0, ℝ)) :
    ι → C(Set.Iic L, ℝ) :=
  fun i => (brownianIncrementPath r (w i)).restrict (Set.Iic L)

end PathLaws

end
