module

public import PathLaws.LastPassage.AirySheetActualCoupling
public import PathLaws.LastPassage.AirySheetBrownianJointLimitWired
public import PathLaws.LastPassage.BrownianMelonJumpLimitWired
public import PathLaws.LastPassage.AirySheetActualMeetingWired

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped Topology

namespace PathLaws.DL
open PathLaws.BrownianBridgeGibbs

local notation "Sheet" => C(ℝ × ℝ, ℝ)
local macro "paddedLaw" : term =>
  `(fun n : ℕ => (rescaledBrownianMelonLaw ⟨n + 1, Nat.succ_pos n⟩).map
    (fun f i => if h : i < n + 1 then f ⟨i, h⟩ else 0))
local notation "preliminaryLaw(" law ")" => (fun n : ℕ =>
  ProbabilityMeasure.map law (fun B => preliminaryAirySheet (sheetBrownianRows n B)))

variable (β : ProbabilityMeasure SheetBrownianEnvironment)
variable (hB : ∀ j : ℤ, IsTwoSidedBrownianReal (fun B : SheetBrownianEnvironment => B j) β.toMeasure)
variable (hind : iIndepFun (fun j (B : SheetBrownianEnvironment) => B j) β.toMeasure)

include hB hind in
/-- DOV `L:sheet-lem`: every prescribed preliminary sheet subsequential
limit couples with the prescribed actual line limit as an Airy sheet law. -/
theorem airySheetLaw_of_preliminary_subseq
    (P : ProbabilityMeasure LineEnsemble) (hP : Tendsto paddedLaw atTop (𝓝 P))
    (φ : ℕ → ℕ) (hφ : StrictMono φ) (σ : ProbabilityMeasure Sheet)
    (hσ : Tendsto (fun n => preliminaryLaw(β) (φ n)) atTop (𝓝 σ)) :
    IsAirySheetLaw P σ := by
  exact airySheetLaw_of_preliminary_subseq_of_deps β hB hind
    (sheetBrownianJointLaw_exists_subseq β hB hind)
    (sheetBrownianJointLaw_ae_lift β)
    (ae_sheet_melon_jump_limit_asymptotic β hB hind)
    (ae_sheet_melon_eventually_meeting_provider β hB hind)
    P hP φ hφ σ hσ

end PathLaws.DL
