module

public import PathLaws.LastPassage.FiniteExtrema

@[expose] public section

namespace PathLaws.DL

/-- The last-passage value equals the endpoint difference minus the gap infimum (DOV §2.1, E:lp-gaps-cont). -/
theorem lastPassage_eq_endpoints_sub_sInf_gapSum_provider {k : ℕ} (f : RowProfiles k)
    (xy : TimeInterval) :
    lastPassage f xy = f (Fin.last k) xy.val.2 - f 0 xy.val.1 -
      sInf (Set.range (gapSum f (xy := xy))) :=
by
  exact lastPassage_eq_endpoints_sub_sInf_gapSum_ordinary f xy

end PathLaws.DL

end
