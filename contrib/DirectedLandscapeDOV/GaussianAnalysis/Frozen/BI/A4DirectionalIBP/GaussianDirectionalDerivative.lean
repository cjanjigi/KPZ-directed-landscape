module

public import GaussianAnalysis.Frozen.BI.A4DirectionalIBP.ScalarSectionDerivative
public import GaussianAnalysis.Frozen.BI.A4DirectionalIBP.GaussianResidualWithAux

@[expose] public section



namespace GaussianAnalysis

noncomputable def gaussianDirectionalDerivative {H Ω A : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] (W : H → Ω → ℝ)
    (g : {g : H // g ≠ 0}) (U : Ω → A)
    (q : ℝ × ((H → ℝ) × A) → ℝ) (ω : Ω) : ℝ :=
  ‖g.val‖ * scalarSectionDerivative q
    (W (unitDirection g) ω, gaussianResidualWithAux W g U ω)

end GaussianAnalysis

end
