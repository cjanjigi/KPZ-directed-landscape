module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.Topology.Instances.NNReal.Lemmas

@[expose] public section

namespace PathLaws

open Set
open scoped NNReal

def brownianSegment (T : ℝ≥0) (x : ℝ) (w : C(ℝ≥0, ℝ)) : C(Set.Icc (0 : ℝ) (T : ℝ), ℝ) :=
  ⟨fun u => x + w ⟨u.1, u.2.1⟩, by fun_prop⟩

end PathLaws

end
