module

public import Mathlib.Topology.CompactOpen
public import Mathlib.Topology.Compactness.SigmaCompact

/-! Compatible continuous paths on the members of a compact exhaustion glue to a
continuous path, with continuous dependence in the compact-open topology. -/

public section

open Filter Set
open scoped Topology

namespace KPZDirectedLandscape.FieldProbability

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
variable (K : CompactExhaustion X)

/-- Successive restrictions agree in a compatible family. -/
private def exhaustionCompatible (p : ∀ j, C(K j, Y)) : Prop :=
  ∀ j, (p (j + 1)).comp (ContinuousMap.inclusion (K.subset_succ j)) = p j

private theorem isClosed_exhaustionCompatible [T2Space Y] :
    IsClosed {p : ∀ j, C(K j, Y) | exhaustionCompatible K p} := by
  have heq : {p : ∀ i, C(K i, Y) | exhaustionCompatible K p} =
      ⋂ j, {p : ∀ i, C(K i, Y) |
        (p (j + 1)).comp (ContinuousMap.inclusion (K.subset_succ j)) = p j} := by
    ext p
    simp only [mem_iInter, mem_ofPred_eq, exhaustionCompatible]
  rw [heq]
  exact isClosed_iInter fun j =>
    isClosed_eq ((ContinuousMap.continuous_precomp _).comp (continuous_apply (j + 1)))
      (continuous_apply j)

private theorem exhaustionCompatible_apply {p : ∀ j, C(K j, Y)}
    (hp : exhaustionCompatible K p) {i j : ℕ} (hij : i ≤ j) (x : K i) :
    p j ⟨x, K.subset hij x.property⟩ = p i x := by
  induction j, hij using Nat.le_induction with
  | base => rfl
  | succ j hij ih =>
    calc
      p (j + 1) ⟨x, K.subset (Nat.le_succ_of_le hij) x.property⟩ =
          p j ⟨x, K.subset hij x.property⟩ :=
        DFunLike.congr_fun (hp j) ⟨x, K.subset hij x.property⟩
      _ = p i x := ih

/-- Evaluate at the first exhaustion member containing the point. -/
private noncomputable def exhaustionGlueFun (p : ∀ j, C(K j, Y)) (x : X) : Y :=
  p (K.find x) ⟨x, K.mem_find x⟩

private theorem exhaustionGlueFun_eq {p : ∀ j, C(K j, Y)}
    (hp : exhaustionCompatible K p) (j : ℕ) (x : K j) :
    exhaustionGlueFun K p x = p j x :=
  (exhaustionCompatible_apply K hp (K.mem_iff_find_le.mp x.property)
    ⟨x, K.mem_find x⟩).symm

/-- Glue the local paths, using a neighborhood window to check continuity at each point. -/
private noncomputable def exhaustionGlue
    (p : {p : ∀ j, C(K j, Y) | exhaustionCompatible K p}) : C(X, Y) where
  toFun := exhaustionGlueFun K p.val
  continuous_toFun := by
    refine continuous_iff_continuousAt.mpr fun x => ?_
    obtain ⟨j, hj⟩ := K.exists_mem_nhds x
    have hg : ContinuousOn (exhaustionGlueFun K p.val) (K j) :=
      continuousOn_iff_continuous_domRestrict.mpr
        ((p.val j).continuous.congr fun y => (exhaustionGlueFun_eq K p.property j y).symm)
    exact (hg x (mem_of_mem_nhds hj)).continuousAt hj

private theorem exhaustionGlue_restrict
    (p : {p : ∀ j, C(K j, Y) | exhaustionCompatible K p}) (j : ℕ) :
    (exhaustionGlue K p).restrict (K j) = p.val j :=
  ContinuousMap.ext (exhaustionGlueFun_eq K p.property j)

/-- Testing on a compact subset reduces to precomposition of one coordinate projection. -/
private theorem continuous_exhaustionGlue :
    Continuous (exhaustionGlue (Y := Y) K) := by
  refine continuous_iff_continuousAt.mpr fun p => ?_
  apply (ContinuousMap.tendsto_compactOpen_iff_forall _ _).mpr
  intro s hs
  obtain ⟨j, hsj⟩ := K.exists_superset_of_isCompact hs
  have heq (q : {q : ∀ i, C(K i, Y) | exhaustionCompatible K q}) :
      (exhaustionGlue K q).restrict s = (q.val j).comp (ContinuousMap.inclusion hsj) :=
    ContinuousMap.ext fun x => exhaustionGlueFun_eq K q.property j ⟨x, hsj x.property⟩
  simp only [heq]
  exact ((ContinuousMap.continuous_precomp (ContinuousMap.inclusion hsj)).comp
    ((continuous_apply j).comp continuous_subtype_val)).continuousAt

/-- The global paths whose restrictions lie in prescribed compact sets form a compact set. -/
theorem isCompact_setOf_restrict_exhaustion_mem [T2Space Y]
    (G : ∀ j, Set C(K j, Y)) (hG : ∀ j, IsCompact (G j)) :
    IsCompact {f : C(X, Y) | ∀ j, f.restrict (K j) ∈ G j} := by
  let A : Set {p : ∀ j, C(K j, Y) | exhaustionCompatible K p} :=
    Subtype.val ⁻¹' {p | ∀ j, p j ∈ G j}
  have hA : IsCompact A :=
    Topology.IsClosedEmbedding.subtypeVal (isClosed_exhaustionCompatible K)
      |>.isCompact_preimage (isCompact_pi_infinite hG)
  have heq : exhaustionGlue K '' A = {f : C(X, Y) | ∀ j, f.restrict (K j) ∈ G j} := by
    ext f
    constructor
    · rintro ⟨p, hp, rfl⟩ j
      rw [exhaustionGlue_restrict]
      exact hp j
    · intro hf
      let p : {p : ∀ j, C(K j, Y) | exhaustionCompatible K p} :=
        ⟨fun j => f.restrict (K j), fun _ => ContinuousMap.ext fun _ => rfl⟩
      refine ⟨p, hf, ContinuousMap.ext fun x => ?_⟩
      change exhaustionGlueFun K p.val x = f x
      exact exhaustionGlueFun_eq K p.property (K.find x) ⟨x, K.mem_find x⟩
  rw [← heq]
  exact hA.image (continuous_exhaustionGlue K)

end KPZDirectedLandscape.FieldProbability
