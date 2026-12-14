module

public import KPZDirectedLandscape.KPZFixedPoint.Representation.FiniteWedgeCdf
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import KPZDirectedLandscape.KPZFixedPoint.Cells.Coordinates
import KPZDirectedLandscape.TASEP.Law.Mass
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

/-!
# Real observation arrays at positive mesh

Push the packed particle law through the height readout in the rightmost frame.
The pushforward gives the same orthant and coordinate events used in the packed CDF.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace KPZDirectedLandscape.KPZFixedPoint

open TASEP

private noncomputable def weakLawReadout {m : ℕ} (h : FiniteWedge) (ε r : Positive)
    (ξ : Fin m → ℝ) (y : Config (packedSites (packedWedge h) ε).card) : Fin m → ℝ :=
  fun i => packedHeight (packedWedge h) ε r y (ξ i - h.sites.max' h.nonempty)

/-- The joint real height law in the rightmost packed frame. -/
noncomputable def weakLawArray {m : ℕ} (h : FiniteWedge) (ε r : Positive)
    (ξ : Fin m → ℝ) : ProbabilityMeasure (Fin m → ℝ) := by
  let μ := law (packedMicroTime ε r) (configOfSites (packedSites (packedWedge h) ε))
  let : IsProbabilityMeasure μ := law_isProbabilityMeasure _ _
  exact ⟨μ.map (weakLawReadout h ε r ξ),
    Measure.isProbabilityMeasure_map_iff Measurable.of_discrete.aemeasurable |>.2 inferInstance⟩

private theorem weakLawArray_cdf {m : ℕ} (h : FiniteWedge) (ε r : Positive)
    (ξ b : Fin m → ℝ) :
    (weakLawArray h ε r ξ : Measure (Fin m → ℝ)).real (Iic b) =
      packedCdf (packedWedge h) ε r (fun i => ξ i - h.sites.max' h.nonempty) b := by
  change (Measure.map _ _).real _ = _
  rw [map_measureReal_apply Measurable.of_discrete measurableSet_Iic]
  rfl

private theorem weakLawArray_coordinate {m : ℕ} (h : FiniteWedge) (ε r : Positive)
    (ξ : Fin m → ℝ) (i : Fin m) (b : ℝ) :
    (weakLawArray h ε r ξ : Measure (Fin m → ℝ)).real {y | y i ≤ b} =
      packedCdf (packedWedge h) ε r (fun _ : Fin 1 => ξ i - h.sites.max' h.nonempty)
        (fun _ => b) := by
  change (Measure.map _ _).real _ = _
  have hs : MeasurableSet {y : Fin m → ℝ | y i ≤ b} :=
    measurable_pi_apply i measurableSet_Iic
  rw [map_measureReal_apply Measurable.of_discrete hs]
  unfold packedCdf
  congr 1
  ext y
  exact ⟨fun hy _ => hy, fun hy => hy 0⟩

/-- Reciprocal meshes along the positive integers. -/
noncomputable def weakLawMesh (n : ℕ) : Positive :=
  ⟨((n : ℝ) + 1)⁻¹, inv_pos.mpr (by positivity)⟩

private theorem weakLawMesh_tendsto : Tendsto weakLawMesh atTop positiveAtZero := by
  unfold positiveAtZero
  apply tendsto_comap_iff.mpr
  have hn : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  exact tendsto_inv_atTop_nhdsGT_zero.comp hn

theorem weakLawArray_tendsto_orthant {m : ℕ} (h : FiniteWedge) (r : Positive)
    (ξ : Fin m → ℝ) (hξ : StrictMono ξ) (b : Fin m → ℝ) :
    Tendsto (fun n => (weakLawArray h (weakLawMesh n) r ξ : Measure (Fin m → ℝ)).real (Iic b))
      atTop (𝓝 (mqrCdf h r ξ hξ b)) := by
  simp_rw [weakLawArray_cdf]
  exact (tendsto_packedCdf_mqrCdf h r ξ hξ b).comp weakLawMesh_tendsto

theorem weakLawArray_tendsto_coordinate {m : ℕ} (h : FiniteWedge) (r : Positive)
    (ξ : Fin m → ℝ) (i : Fin m) (b : ℝ) :
    Tendsto (fun n => (weakLawArray h (weakLawMesh n) r ξ : Measure (Fin m → ℝ)).real
      {y | y i ≤ b}) atTop (𝓝 (mqrCdfOne h r (ξ i) b)) := by
  simp_rw [weakLawArray_coordinate]
  exact (tendsto_packedCdf_mqrCdf h r (fun _ : Fin 1 => ξ i)
    (fun _ _ hij => (hij.ne (Subsingleton.elim _ _)).elim) (fun _ => b)).comp weakLawMesh_tendsto

end KPZDirectedLandscape.KPZFixedPoint
