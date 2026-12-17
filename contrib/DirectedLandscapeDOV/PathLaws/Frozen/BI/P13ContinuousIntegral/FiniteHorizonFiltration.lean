module

public import Mathlib.Probability.Process.Filtration

@[expose] public section

namespace PathLaws

open MeasureTheory Set
open scoped NNReal ENNReal

def finiteHorizonFiltration
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (T : ℝ≥0) :
    Filtration (Set.Iic T) mΩ where
  seq := fun u => ℱ u.1
  mono' := fun _ _ h => ℱ.mono h
  le' := fun u => ℱ.le u.1

end PathLaws

end
