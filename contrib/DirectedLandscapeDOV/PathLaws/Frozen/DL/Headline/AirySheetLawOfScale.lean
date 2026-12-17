module

public import PathLaws.Frozen.DL.Headline.AirySheetOfScale

@[expose] public section

open MeasureTheory

namespace PathLaws.DL.Draft

noncomputable def airySheetLawOfScale (σ : ProbabilityMeasure C(ℝ × ℝ, ℝ)) (s : ℝ)
    (hs : 0 < s) : Measure C(ℝ × ℝ, ℝ) :=
  σ.toMeasure.map (airySheetOfScale s hs)

end PathLaws.DL.Draft

end
