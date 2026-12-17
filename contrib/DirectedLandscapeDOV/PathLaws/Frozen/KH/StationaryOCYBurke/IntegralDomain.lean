module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Distributions.Gamma
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.HasLaw
public import Mathlib.Topology.Instances.ENNReal.Lemmas
public import PathLaws.Frozen.KH.StationaryOCYBurke.Environment
public import PathLaws.Frozen.KH.StationaryOCYBurke.Normalization
public import PathLaws.Frozen.KH.StationaryOCYBurke.PositiveReal
public import PathLaws.Frozen.KH.StationaryOCYBurke.Reference
public import PathLaws.Frozen.KH.StationaryOCYBurke.Weight

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace PathLaws.StationaryOCY

def integral_domain {n : ℕ} (β : PositiveReal) (B : Environment n) : Prop :=
  ∀ (x : ℝ) (k : Fin (n + 1)),
    Integrable (weight β B x k) (reference β (n - k.val)) ∧
      0 < normalization β (n - k.val) * ∫ γ, weight β B x k γ ∂reference β (n - k.val)

end PathLaws.StationaryOCY

end
