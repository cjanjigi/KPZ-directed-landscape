module

public import PathLaws.Frozen.DL.Headline.IsAirySheet
public import PathLaws.Frozen.DL.Headline.DirectedLandscapeDomain
public import PathLaws.LastPassage.ContinuumLandscapeLawInterface

@[expose] public section

open MeasureTheory

namespace PathLaws.DL.Draft

def IsDirectedLandscapeLaw (P : ProbabilityMeasure C(DirectedLandscapeDomain, ℝ)) : Prop :=
  ∃ σ : ProbabilityMeasure C(ℝ × ℝ, ℝ), IsAirySheet σ ∧ IsContinuumLandscapeLaw σ P

end PathLaws.DL.Draft

end
