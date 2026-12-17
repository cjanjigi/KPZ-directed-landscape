module

public import PathLaws.LastPassage.FiniteExtrema

@[expose] public section

namespace PathLaws.DL

/-- The length range is nonempty, compact and bounded (DOV §2.1, E:lp-gaps-cont). -/
theorem pathLength_range_compact_bounded_provider {k : ℕ} (f : RowProfiles k)
    (xy : TimeInterval) :
    (Set.range (pathLength f xy)).Nonempty ∧
      IsCompact (Set.range (pathLength f xy)) ∧
      BddAbove (Set.range (pathLength f xy)) ∧
      BddBelow (Set.range (pathLength f xy)) :=
by
  exact pathLength_range_compact_bounded_ordinary f xy

end PathLaws.DL

end
