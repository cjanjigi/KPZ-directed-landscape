module

public import GaussianAnalysis.Frozen.BI.A3JointRepresentative.BasisPartialSum

@[expose] public section

open Filter
open scoped Topology

namespace GaussianAnalysis

noncomputable def basisSeriesRepresentative {H Ω ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [Encodable ι]
    (b : HilbertBasis ι ℝ H) (W : H → Ω → ℝ)
    (h : H) (ω : Ω) : ℝ := by
  classical
  exact
    if hc : ∃ l : ℝ,
        Tendsto (fun n => basisPartialSum b W n h ω) atTop (𝓝 l)
    then Classical.choose hc
    else 0

end GaussianAnalysis

end
