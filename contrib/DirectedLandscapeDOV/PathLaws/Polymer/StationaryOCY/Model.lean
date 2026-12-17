module

public import PathLaws.Frozen.KH.StationaryOCYBurke.PositiveReal
public import PathLaws.Frozen.KH.StationaryOCYBurke.Environment
public import PathLaws.Frozen.KH.StationaryOCYBurke.JumpTimes
public import PathLaws.Frozen.KH.StationaryOCYBurke.Jump
public import PathLaws.Frozen.KH.StationaryOCYBurke.Simplex
public import PathLaws.Frozen.KH.StationaryOCYBurke.Reference
public import PathLaws.Frozen.KH.StationaryOCYBurke.Normalization
public import PathLaws.Frozen.KH.StationaryOCYBurke.H
public import PathLaws.Frozen.KH.StationaryOCYBurke.Weight
public import PathLaws.Frozen.KH.StationaryOCYBurke.IntegralDomain
public import PathLaws.Frozen.KH.StationaryOCYBurke.Model
public import PathLaws.Frozen.KH.StationaryOCYBurke.Z
public import PathLaws.Frozen.KH.StationaryOCYBurke.F
public import PathLaws.Frozen.KH.StationaryOCYBurke.Q
public import PathLaws.Frozen.KH.StationaryOCYBurke.V
public import PathLaws.Frozen.KH.StationaryOCYBurke.G
public import PathLaws.Frozen.KH.StationaryOCYBurke.DownRightPath
public import PathLaws.Frozen.KH.StationaryOCYBurke.OneLevelPath
public import PathLaws.Frozen.KH.StationaryOCYBurke.HorizontalInterval
public import PathLaws.Frozen.KH.StationaryOCYBurke.HorizontalAlong
public import PathLaws.Frozen.KH.StationaryOCYBurke.Horizontal
public import PathLaws.Frozen.KH.StationaryOCYBurke.OutputSpace
public import PathLaws.Frozen.KH.StationaryOCYBurke.OutputSpaceMeasurable
public import PathLaws.Frozen.KH.StationaryOCYBurke.PathOutput
public import PathLaws.Frozen.KH.StationaryOCYBurke.FreeEnergyOutput
public import PathLaws.Frozen.KH.StationaryOCYBurke.ScaledLogGammaLaw
public import PathLaws.Frozen.KH.StationaryOCYBurke.IsStandardBrownianOn
public import PathLaws.Frozen.KH.StationaryOCYBurke.ClosedSimplex
public import PathLaws.Frozen.KH.StationaryOCYBurke.LastPassageEnergy
public import PathLaws.Frozen.KH.StationaryOCYBurke.LastPassageDomain
public import PathLaws.Frozen.KH.StationaryOCYBurke.LastPassageModel
public import PathLaws.Frozen.KH.StationaryOCYBurke.L
public import PathLaws.Frozen.KH.StationaryOCYBurke.LppVertical
public import PathLaws.Frozen.KH.StationaryOCYBurke.LppOutput
public import PathLaws.Frozen.KH.StationaryOCYBurke.LppHorizontal
public import PathLaws.Frozen.KH.StationaryOCYBurke.RTerminalEnvironment
public import PathLaws.Frozen.KH.StationaryOCYBurke.RZeroTemperatureDomain
public import PathLaws.Frozen.KH.StationaryOCYBurke.RModel
public import PathLaws.Frozen.KH.StationaryOCYBurke.RAtTemperature
public import PathLaws.Frozen.KH.StationaryOCYBurke.RAtZero
public import PathLaws.Frozen.KH.StationaryOCYBurke.RH
public import PathLaws.Frozen.KH.StationaryOCYBurke.RZ
public import PathLaws.Frozen.KH.StationaryOCYBurke.RF
public import PathLaws.Frozen.KH.StationaryOCYBurke.RL
public import PathLaws.Frozen.KH.StationaryOCYBurke.RUniformError
public import PathLaws.Frozen.KH.StationaryOCYBurke.RZeroTemperatureLimit

public import PathLaws.Polymer.StationaryOneLevel.Basic
public import PathLaws.Brownian.DriftedLaws
public import Mathlib.Probability.Distributions.Gamma
public import Mathlib.Probability.HasLaw
public import Mathlib.MeasureTheory.Constructions.Pi

@[expose] public section

/-!
# Stationary O'Connell–Yor polymers on all levels

Z: arXiv:2609.18214v1, `sec:model`, `eq:reference`, `eq:shifted-reference`,
`eq:H`, `eq:Z`, `eq:Q`, `eq:top`, `eq:vertical`, `subsec:path-variables`,
`eq:BLPP-value`, `eq:BLPP-vertical`.
The printed Poisson normalization and terminal point mass are retained (ZH-E1
is not an erratum). ZH-E2 and ZH-E8 concern intermediate proof identities;
neither changes these definitions. ZH-E6 remains a proof obligation at every
terminal level; no localization or moment estimates are assumptions here.

Tail coordinates list gamma_(k+1), ..., gamma_n; gamma_k is fixed at zero.
At one jump the reference law is the imported one-level reference, transported
to its one-coordinate product space. The one-level comparison statements are
in the companion file. All partition integrals and logarithms are restricted
to the actual finite positive integral domain. Last-passage suprema likewise
have a boundedness guard, whose almost-sure validity is a theorem to prove.
-/

open MeasureTheory ProbabilityTheory Set
open scoped NNReal
open scoped ENNReal

namespace PathLaws.StationaryOCY

/-! ## The zero-temperature input used in Z `cor:BLPP-Burke`

R is arXiv:2609.02064v1, `Z_gen`, `not_zero`, `zero_sec`, `FE_blpp`,
`unif_Lp0`, and `as_zero`. The parameter alpha is R's terminal strength;
alpha = 1 is Z's stationary model. The domain below holds simultaneously
at every positive inverse temperature, so the limit uses one Brownian
environment throughout. Its almost-sure validity is a separate assertion,
not an additional estimate assumed by the Burke corollary. No r1 definition
is generalized or changed.
-/

namespace R

end R

end PathLaws.StationaryOCY
