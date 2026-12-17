module

public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real

@[expose] public section

open MeasureTheory Set ENNReal NNReal

namespace PathLaws

noncomputable def weightedLaw {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    (P : Measure Ω) (X : Ω → S) (w : Ω → ℝ≥0)
    (_hX : AEMeasurable X P) (_hw : AEMeasurable w P) : Measure S :=
  (P.withDensity (fun ω => (w ω : ℝ≥0∞))).map X

end PathLaws

end
