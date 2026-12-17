module

public import GaussianAnalysis.Frozen.BI.A4DirectionalIBP.OrthogonalResidual

@[expose] public section



namespace GaussianAnalysis

noncomputable def gaussianResidualWithAux {H Ω A : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] (W : H → Ω → ℝ)
    (g : {g : H // g ≠ 0}) (U : Ω → A) (ω : Ω) : (H → ℝ) × A :=
  (orthogonalResidual W g ω, U ω)

end GaussianAnalysis

end
