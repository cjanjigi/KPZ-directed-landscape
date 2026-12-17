module

public import PathLaws.Frozen.DL.Headline.AirySheetErrorWeight
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

@[expose] public section

open Filter MeasureTheory
open scoped Topology

namespace PathLaws.DL.Draft

def AirySheetErrorsAsymptoticallySmall {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (o : ℕ → Ω → C(ℝ × ℝ, ℝ)) : Prop :=
  (∀ n, Measurable (o n)) ∧
  ∀ (K : Set (ℝ × ℝ)) (hK : IsCompact K), ∃ (a : ℝ) (ha : 1 < a),
    (∀ᶠ n : ℕ in atTop,
      Integrable (fun w => airySheetErrorWeight K hK a ha (o n w)) μ) ∧
    Tendsto (fun n => ∫ w, airySheetErrorWeight K hK a ha (o n w) ∂μ) atTop (𝓝 1)

end PathLaws.DL.Draft

end
