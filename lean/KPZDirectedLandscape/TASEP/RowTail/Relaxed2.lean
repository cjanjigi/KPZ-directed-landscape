module

public import KPZDirectedLandscape.TASEP.RowTail.Terminal3
import KPZDirectedLandscape.TASEP.RowTail.Relaxed

/-! The unrestricted array sum in BFPS Lemma 3.2, before eliminating
crossings. Extend the sum from the fixed-edge subtype by zero. -/

public section

open scoped BigOperators Classical NNReal

namespace KPZDirectedLandscape.TASEP

private theorem rowTail_hasSum_indicator {α β : Type} {s : Set α} (e : β ≃ s)
    (f : α → ℝ) (r : ℝ) (h : HasSum (fun b => f (e b).val) r) :
    HasSum (s.indicator f) r := by
  have hs : HasSum (f ∘ Subtype.val : s → ℝ) r := e.hasSum_iff.mp h
  exact hasSum_subtype_iff_indicator.mp hs

theorem hasSum_bfps_relaxed {N : ℕ} (t : ℝ≥0) (y x : Config N) :
    HasSum (fun A : ParticleArray N => if arrayEdge A = x.val ∧ arrayRelaxed A then
      arrayTerminalWeight (bfpsTerminal t y) A else 0) (schutzDet t y x.val) := by
  let s : Set (ParticleArray N) := {A | arrayEdge A = x.val ∧ arrayRelaxed A}
  let f : ParticleArray N → ℝ := arrayTerminalWeight (bfpsTerminal t y)
  let e : RowTailIncrements N ≃ s := rowTailArrayEquiv x.val
  have hd : HasSum (fun d : RowTailIncrements N => f (e d).val) (schutzDet t y x.val) := by
    change HasSum (fun d : RowTailIncrements N => f (rowTailArray x.val d)) (schutzDet t y x.val)
    exact (rowTail_terminal_hasSum t y x.val).1
  apply (rowTail_hasSum_indicator e f (schutzDet t y x.val) hd).congr_fun
  intro A
  by_cases h : arrayEdge A = x.val ∧ arrayRelaxed A
  · rw [ite_eq_left h, Set.indicator_of_mem (show A ∈ s from h)]
  · rw [ite_eq_right h, Set.indicator_of_notMem (show A ∉ s from h)]

end KPZDirectedLandscape.TASEP
