module

public import KPZDirectedLandscape.Frozen.Defs.MqrCdf
public import KPZDirectedLandscape.TASEP.Pack.Wedge
public import Mathlib.Topology.ContinuousMap.Basic
import KPZDirectedLandscape.KPZFixedPoint.Representation.FiniteWedgeCdf

/-! The CDF of a continuous profile is the infimum over its nonempty finite graph restrictions. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace KPZDirectedLandscape.KPZFixedPoint

abbrev ParabolicProfile := {h : C(ℝ, ℝ) // ∃ M c : ℝ, 0 < c ∧ ∀ x, h x ≤ M - c * x ^ 2}

def graphWedge (h : C(ℝ, ℝ)) (s : Finset ℝ) (hs : s.Nonempty) : FiniteWedge :=
  ⟨s, hs, fun x => h x⟩

noncomputable def profileCdf {m : ℕ} (h : ParabolicProfile) (r : TASEP.Positive)
    (ξ : Fin m → ℝ) (hξ : StrictMono ξ) (b : Fin m → ℝ) : ℝ :=
  sInf {c | ∃ (s : Finset ℝ) (hs : s.Nonempty), c = mqrCdf (graphWedge h.val s hs) r ξ hξ b}

private theorem graphRestrictionCdfValues_nonempty {m : ℕ}
    (h : ParabolicProfile) (r : TASEP.Positive)
    (ξ : Fin m → ℝ) (hξ : StrictMono ξ) (b : Fin m → ℝ) :
    {c | ∃ (s : Finset ℝ) (hs : s.Nonempty),
      c = mqrCdf (graphWedge h.val s hs) r ξ hξ b}.Nonempty :=
  ⟨_, {0}, Finset.singleton_nonempty 0, rfl⟩

private theorem graphRestrictionCdfValues_bddBelow {m : ℕ}
    (h : ParabolicProfile) (r : TASEP.Positive)
    (ξ : Fin m → ℝ) (hξ : StrictMono ξ) (b : Fin m → ℝ) :
    BddBelow {c | ∃ (s : Finset ℝ) (hs : s.Nonempty),
      c = mqrCdf (graphWedge h.val s hs) r ξ hξ b} := by
  refine ⟨0, ?_⟩
  rintro _ ⟨s, hs, rfl⟩
  exact (mqrCdf_mem_Icc (graphWedge h.val s hs) r ξ hξ b).1

theorem profileCdf_le_graphWedge {m : ℕ} (h : ParabolicProfile) (r : TASEP.Positive)
    (ξ : Fin m → ℝ) (hξ : StrictMono ξ) (b : Fin m → ℝ) (s : Finset ℝ) (hs : s.Nonempty) :
    profileCdf h r ξ hξ b ≤ mqrCdf (graphWedge h.val s hs) r ξ hξ b :=
  csInf_le (graphRestrictionCdfValues_bddBelow h r ξ hξ b) ⟨s, hs, rfl⟩

theorem le_profileCdf {m : ℕ} (h : ParabolicProfile) (r : TASEP.Positive)
    (ξ : Fin m → ℝ) (hξ : StrictMono ξ) (b : Fin m → ℝ) {c : ℝ}
    (hc : ∀ (s : Finset ℝ) (hs : s.Nonempty), c ≤ mqrCdf (graphWedge h.val s hs) r ξ hξ b) :
    c ≤ profileCdf h r ξ hξ b := by
  refine le_csInf (graphRestrictionCdfValues_nonempty h r ξ hξ b) ?_
  rintro _ ⟨s, hs, rfl⟩
  exact hc s hs

theorem profileCdf_mem_Icc {m : ℕ} (h : ParabolicProfile) (r : TASEP.Positive)
    (ξ : Fin m → ℝ) (hξ : StrictMono ξ) (b : Fin m → ℝ) :
    profileCdf h r ξ hξ b ∈ Icc 0 1 := by
  refine ⟨le_profileCdf h r ξ hξ b (fun s hs => ?_), ?_⟩
  · exact (mqrCdf_mem_Icc (graphWedge h.val s hs) r ξ hξ b).1
  · have hs : ({0} : Finset ℝ).Nonempty := Finset.singleton_nonempty 0
    exact (profileCdf_le_graphWedge h r ξ hξ b {0} hs).trans
      (mqrCdf_mem_Icc (graphWedge h.val {0} hs) r ξ hξ b).2

end KPZDirectedLandscape.KPZFixedPoint
