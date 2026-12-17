module

public import GaussianAnalysis.Frozen.BI.A4DirectionalIBP.UnitDirection

@[expose] public section



namespace GaussianAnalysis

noncomputable def orthogonalResidual {H Ω : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] (W : H → Ω → ℝ)
    (g : {g : H // g ≠ 0}) (ω : Ω) (h : H) : ℝ :=
  W (h - inner ℝ h (unitDirection g) • unitDirection g) ω

end GaussianAnalysis

end
