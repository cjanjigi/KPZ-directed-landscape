module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Topology.Instances.NNReal.Lemmas

@[expose] public section

namespace PathLaws

open Set
open scoped NNReal

noncomputable def compensatedBrownianExponential
    {Ω ι : Type*} [Fintype ι] {T : ℝ≥0}
    (X : Iic T → Ω → EuclideanSpace ℝ ι) (θ : EuclideanSpace ℝ ι) :
    Iic T → Ω → ℂ :=
  fun u ω => Complex.exp
    (Complex.I * (inner ℝ θ (X u ω) : ℂ) +
      ((‖θ‖ ^ 2 * (u.1 : ℝ) / 2 : ℝ) : ℂ))

end PathLaws

end
