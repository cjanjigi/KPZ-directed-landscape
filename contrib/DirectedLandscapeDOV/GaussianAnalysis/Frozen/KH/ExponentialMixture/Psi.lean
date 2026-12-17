module

public import GaussianAnalysis.Frozen.BI.A1Mollifier.RealMollifier
public import GaussianAnalysis.Frozen.KH.ExponentialMixture.PsiIntegrable
public import GaussianAnalysis.Frozen.KH.ExponentialMixture.Theta
public import GaussianAnalysis.Mollifier.Real
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section

open MeasureTheory Filter
open scoped Topology ENNReal ContDiff

namespace GaussianAnalysis

noncomputable def psi (φ : RealMollifier) (ε : {r : ℝ // 0 < r}) (r : ℝ) : ℝ :=
  let f : {f : ℝ → ℝ // Integrable f} :=
    ⟨fun z => theta φ ε (r - z) * φ.rescale ε z, psi_integrable φ ε r⟩
  ∫ z, f.val z

end GaussianAnalysis

end
