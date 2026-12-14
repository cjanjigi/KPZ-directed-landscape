module

public import KPZDirectedLandscape.Defs.Field
public import KPZDirectedLandscape.Defs.Fredholm
public import Mathlib.Data.PNat.Basic
import Mathlib.Topology.Order.Lattice

/-! The directed-landscape characterization through finite-wedge KPZ fixed point
marginals (landscape.tex lines 221–229, 668–672, and 736–742). -/

@[expose] public section

open MeasureTheory Set

namespace KPZDirectedLandscape

/-- The spatial profile at fixed start and times (landscape.tex lines 136–139 and 176–179). -/
def fieldRow (s t : ℝ) (hst : s < t) (x : ℝ) (K : Field) : C(ℝ, ℝ) :=
  K.comp ⟨fun y => ⟨(x, s, y, t), hst⟩, by fun_prop⟩

/-- The spatial profile at fixed destination and times (landscape.tex lines 176–179, 225–229). -/
def fieldColumn (s t : ℝ) (hst : s < t) (y : ℝ) (K : Field) : C(ℝ, ℝ) :=
  K.comp ⟨fun x => ⟨(x, s, y, t), hst⟩, by fun_prop⟩

/-- A fixed-start profile depends continuously on the field. -/
theorem continuous_fieldRow (s t : ℝ) (hst : s < t) (x : ℝ) :
    Continuous (fieldRow s t hst x) :=
  ContinuousMap.continuous_precomp _

/-- A fixed-destination profile depends continuously on the field. -/
theorem continuous_fieldColumn (s t : ℝ) (hst : s < t) (y : ℝ) :
    Continuous (fieldColumn s t hst y) :=
  ContinuousMap.continuous_precomp _

/-- The forward action on finite wedge data, obtained by taking a genuine nonempty
finite maximum (landscape.tex lines 177–179, 225–229, and 668–672). -/
noncomputable def evolveWedge (K : Field) (h : FiniteWedge) (s t : ℝ) (hst : s < t)
    (y : ℝ) : ℝ :=
  h.sites.attach.sup' (Finset.attach_nonempty_iff.mpr h.nonempty)
    (fun x => h.height x + fieldAt K s t hst x y)

/-- The continuous spatial profile of the finite-wedge action
(landscape.tex lines 149–154, 177–179 and 668–672). -/
noncomputable def evolveWedgeProfile (h : FiniteWedge) (s t : ℝ) (hst : s < t) (K : Field) :
    C(ℝ, ℝ) :=
  ⟨evolveWedge K h s t hst, by
    have hcont : Continuous (fun p : Field × ℝ => evolveWedge p.1 h s t hst p.2) := by
      unfold evolveWedge
      refine Continuous.finset_sup'_apply _ fun x _ => continuous_const.add ?_
      have hrow : Continuous (fieldRow s t hst x) := ContinuousMap.continuous_precomp _
      exact (hrow.comp continuous_fst).eval continuous_snd
    exact hcont.comp (continuous_const.prodMk continuous_id)⟩

/-- The finite-wedge profile depends continuously on the field in the compact-open topology. -/
theorem continuous_evolveWedgeProfile (h : FiniteWedge) (s t : ℝ) (hst : s < t) :
    Continuous (evolveWedgeProfile h s t hst) := by
  apply ContinuousMap.continuous_of_continuous_uncurry _
  change Continuous (fun p : Field × ℝ => evolveWedge p.1 h s t hst p.2)
  unfold evolveWedge
  refine Continuous.finset_sup'_apply _ fun x _ => continuous_const.add ?_
  exact ((continuous_fieldRow s t hst x).comp continuous_fst).eval continuous_snd

/-- The directed-landscape law in the finite-wedge KPZ characterization
(landscape.tex lines 221–229, 668–672, and 736–742). The marginal clause uses
MQR (4.7), as in the input to Dauvergne–Zhang Theorem 1.3. -/
def IsDLLaw (μ : FieldLaw) : Prop :=
  increment_independent μ ∧ metric_composition μ ∧
  ∀ (s t : ℝ) (hst : s < t) (h : FiniteWedge) (m : ℕ+)
    (ξ : Fin (m : ℕ) → ℝ) (hξ : StrictMono ξ) (b : Fin (m : ℕ) → ℝ),
    (μ : Measure Field).real {K | ∀ i, evolveWedge K h s t hst (ξ i) ≤ b i} =
      mqrCdf h ⟨t - s, sub_pos.mpr hst⟩ ξ hξ b

end KPZDirectedLandscape
