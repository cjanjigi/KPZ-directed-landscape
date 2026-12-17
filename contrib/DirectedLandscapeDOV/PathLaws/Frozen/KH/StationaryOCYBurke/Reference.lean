module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Distributions.Gamma
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.HasLaw
public import Mathlib.Topology.Instances.ENNReal.Lemmas
public import PathLaws.Frozen.KH.StationaryOCYBurke.Jump
public import PathLaws.Frozen.KH.StationaryOCYBurke.JumpTimes
public import PathLaws.Frozen.KH.StationaryOCYBurke.PositiveReal
public import PathLaws.Frozen.KH.StationaryOCYBurke.Simplex
public import PathLaws.Frozen.KH.StationaryOneLevel.Reference

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace PathLaws.StationaryOCY

noncomputable def reference (β : PositiveReal) (m : ℕ) : Measure (JumpTimes m) :=
  if m = 0 then Measure.dirac (fun _ => 0)
  else if m = 1 then
    (StationaryOneLevel.reference β 0).map (fun γ _ => γ)
  else
    (volume.restrict (simplex m)).withDensity
      (fun γ => ENNReal.ofReal (β.val ^ m * Real.exp (-β.val * jump γ (Fin.last m))))

end PathLaws.StationaryOCY

end
