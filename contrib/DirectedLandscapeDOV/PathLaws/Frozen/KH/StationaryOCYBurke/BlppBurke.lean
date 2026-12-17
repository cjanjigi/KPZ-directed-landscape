-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.Distributions.Gamma
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.HasLaw
public import Mathlib.Topology.Instances.ENNReal.Lemmas
public import PathLaws.Frozen.BI.P2TwoSided.IsTwoSidedBrownianReal
public import PathLaws.Frozen.KH.StationaryOCYBurke.DownRightPath
public import PathLaws.Frozen.KH.StationaryOCYBurke.HorizontalAlong
public import PathLaws.Frozen.KH.StationaryOCYBurke.HorizontalInterval
public import PathLaws.Frozen.KH.StationaryOCYBurke.IsStandardBrownianOn
public import PathLaws.Frozen.KH.StationaryOCYBurke.L
public import PathLaws.Frozen.KH.StationaryOCYBurke.LastPassageModel
public import PathLaws.Frozen.KH.StationaryOCYBurke.LppOutput
public import PathLaws.Frozen.KH.StationaryOCYBurke.LppVertical
public import PathLaws.Frozen.KH.StationaryOCYBurke.OutputSpaceMeasurable
import PathLaws.KH.Provider.StationaryOCYBurke.BlppBurke

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal Topology ENNReal

namespace PathLaws.StationaryOCY

theorem blpp_burke (n : ℕ+)
    (P : Measure (LastPassageModel n.val)) [IsProbabilityMeasure P]
    (hB : ∀ i, IsTwoSidedBrownianReal (fun M => M.val i) P)
    (hind : iIndepFun (fun i => fun M : LastPassageModel n.val => M.val i) P)
    (x : DownRightPath n) :
    iIndepFun (lppOutput x) P ∧
      (∀ k, is_standard_brownian_on (horizontalInterval x k)
        (fun s M => horizontalAlong (fun k u => L M u k) x k s) P) ∧
      (∀ i, HasLaw (fun M => -lppVertical M (x.val i) i) (expMeasure 1) P) ∧
      (∀ᵐ M ∂P, ∀ k, Continuous (horizontalAlong (fun k u => L M u k) x k)) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.StationaryOCY.blpp_burke_provider n P hB hind x
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws.StationaryOCY

end
-- FROZEN_ANCHOR_SUFFIX_END
