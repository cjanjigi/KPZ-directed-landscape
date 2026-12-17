module

public import PathLaws.Frozen.DL.FiniteLastPassage.LastPassage
public import PathLaws.LastPassage.AirySheetCoupledIncrements
public import PathLaws.LastPassage.RescaledBrownianMelon

@[expose] public section

namespace PathLaws.DL.Draft

def airySheetCouplingIdentity {n : ℕ} (B : RowProfiles n) (S o : C(ℝ × ℝ, ℝ)) : Prop :=
  let N : ℕ+ := ⟨n + 1, Nat.succ_pos n⟩
  ∀ (x y : ℝ) (hxy : airySheetPhysicalStart N x ≤ rescaledMelonTime N y),
    lastPassage B ⟨(airySheetPhysicalStart N x, rescaledMelonTime N y), hxy⟩ =
      2 * Real.sqrt (N : ℝ) + 2 * (y - x) * rescaledMelonScale N +
        (N : ℝ) ^ (-(1 / 6 : ℝ)) * (S + o) (x, y)

end PathLaws.DL.Draft

end
