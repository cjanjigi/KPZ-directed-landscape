module

public import PathLaws.Frozen.DL.FiniteLastPassage.RowProfiles

@[expose] public section

namespace PathLaws.DL.Draft

abbrev AirySheetCouplingSpace := C(ℝ × ℝ, ℝ) × (∀ n : ℕ, RowProfiles n)

end PathLaws.DL.Draft

end
