module

public import Mathlib.Topology.Instances.Real.Lemmas

@[expose] public section

open Filter Topology

namespace PathLaws.Queues

def has_left_slope (f : ℝ → ℝ) (a : ℝ) : Prop :=
  Tendsto (fun x : ℝ => f x / x) atBot (𝓝 a)

end PathLaws.Queues

end
