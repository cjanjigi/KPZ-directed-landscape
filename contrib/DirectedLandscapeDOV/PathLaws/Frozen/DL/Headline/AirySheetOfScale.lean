module

public import PathLaws.LastPassage.ContinuumLandscapeLawInterface

@[expose] public section

namespace PathLaws.DL.Draft

noncomputable def airySheetOfScale (s : ℝ) (hs : 0 < s) (S : C(ℝ × ℝ, ℝ)) : C(ℝ × ℝ, ℝ) :=
  continuumLandscapeScaleSheet (s ^ 3) (pow_pos hs 3) S

end PathLaws.DL.Draft

end
