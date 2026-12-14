module

public import KPZDirectedLandscape.TASEP.Poly.Intervals
import KPZDirectedLandscape.TASEP.Poly.Intervals2
import KPZDirectedLandscape.TASEP.Poly.Uniqueness

/-! Existence and uniqueness of the anchored antidifference. -/

public section

namespace KPZDirectedLandscape.TASEP

/-- The anchored antidifference vanishes at the anchor and has backward difference `f`. -/
theorem anchoredDifferenceInverse_spec (a : ℤ) (f : ℤ → ℝ) :
    anchoredDifferenceInverse a f a = 0 ∧
      ∀ z, anchoredDifferenceInverse a f (z - 1) - anchoredDifferenceInverse a f z = f z :=
  ⟨anchoredDifferenceInverse_apply_anchor a f, anchoredDifferenceInverse_sub a f⟩

/-- The zero anchor value and the backward difference equation determine a unique function. -/
theorem anchoredDifferenceInverse_unique (a : ℤ) (f : ℤ → ℝ) :
    ∃! g : ℤ → ℝ, g a = 0 ∧ ∀ z, g (z - 1) - g z = f z := by
  obtain ⟨hinverse_anchor, hinverse_diff⟩ := anchoredDifferenceInverse_spec a f
  refine ⟨anchoredDifferenceInverse a f, ⟨hinverse_anchor, hinverse_diff⟩, ?_⟩
  rintro g ⟨hanchor, hdiff⟩
  exact anchoredDifference_ext (hanchor.trans hinverse_anchor.symm)
    (fun z => (hdiff z).trans (hinverse_diff z).symm)

end KPZDirectedLandscape.TASEP
