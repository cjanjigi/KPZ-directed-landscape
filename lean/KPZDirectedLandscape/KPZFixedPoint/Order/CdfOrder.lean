module

public import KPZDirectedLandscape.KPZFixedPoint.Order.RoundingSlack
public import KPZDirectedLandscape.KPZFixedPoint.WalkClt.GeometricLaw
public import KPZDirectedLandscape.Frozen.Defs.MqrCdf
import KPZDirectedLandscape.KPZFixedPoint.Threshold.Continuity
import KPZDirectedLandscape.TASEP.Height.Bounds2
import KPZDirectedLandscape.TASEP.Height.Labels
import Mathlib.MeasureTheory.Measure.Real

/-! Common-clock event comparison and passage through fixed thresholds to the MQR CDF. -/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace KPZDirectedLandscape.KPZFixedPoint

open TASEP

local instance orderCdfListSpace : MeasurableSpace (List ℤ) := ⊤

private noncomputable def frameCdf {m : ℕ} (h : FiniteWedge) (ε r : Positive)
    (ξ b : Fin m → ℝ) : ℝ :=
  packedCdf (packedWedge h) ε r (fun i => ξ i - h.sites.max' h.nonempty) b

private theorem eventually_frame_labels {m : ℕ} (h : FiniteWedge) (r : Positive)
    (ξ b : Fin m → ℝ) (hξ : StrictMono ξ) :
    ∀ᶠ ε in positiveAtZero, ∃ j : Fin m ↪ Fin (packedSites (packedWedge h) ε).card,
      ∀ i, ((j i).val : ℤ) + 1 =
        observationLabel (packedWedge h) ε r (ξ i - h.sites.max' h.nonempty) (b i) :=
  packed_labels_eventually (packedWedge h) r _ b
    (fun _ _ hij => hξ.injective (sub_left_inj.mp hij))

private theorem eventually_rounding_small {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ ε in positiveAtZero, 9 * Real.sqrt ε.val < δ := by
  have ht : Tendsto (fun ε : Positive => 9 * Real.sqrt ε.val) positiveAtZero (𝓝 0) := by
    simpa only [positiveAtZero, Real.sqrt_zero, mul_zero] using packed_mesh_tendsto_zero.sqrt.const_mul (9 : ℝ)
  exact ht.eventually_lt_const hδ

private theorem frame_order {m : ℕ} (f g : FiniteWedge) (r : Positive)
    (ξ : Fin m → ℝ) (hξ : StrictMono ξ) (b : Fin m → ℝ) {δ : ℝ} (hδ : 0 < δ)
    (hfg : ∀ x, wedgeValue f x ≤ wedgeValue g x) :
    ∀ᶠ ε in positiveAtZero, frameCdf g ε r ξ b ≤ frameCdf f ε r ξ (fun i => b i + δ) := by
  filter_upwards [eventually_frame_labels g r ξ b hξ,
    eventually_frame_labels f r ξ (fun i => b i + δ) hξ, eventually_rounding_small hδ]
    with ε hg hf hsmall
  obtain ⟨jg, hlabelg⟩ := hg
  obtain ⟨jf, hlabelf⟩ := hf
  let L := min (orderStart f ε) (orderStart g ε)
  apply le_of_tendsto_of_tendsto'
    (orderBox_cdf_limit g ε r L ξ b jg hlabelg)
    (orderBox_cdf_limit f ε r L ξ _ jf hlabelf)
  intro n
  let : IsProbabilityMeasure (orderBoxLaw ε r n) := orderBoxLaw_probability ε r n
  refine measureReal_mono ?_ (measure_ne_top _ _)
  intro s hs i
  have hcmp := orderBox_scaled_order f g ε r L (min_le_left _ _) (min_le_right _ _) hfg s (ξ i)
  have he := hs i
  linarith only [hcmp, he, hsmall]

private theorem frame_max_lower {m : ℕ} (f g h : FiniteWedge) (r : Positive)
    (ξ : Fin m → ℝ) (hξ : StrictMono ξ) (b : Fin m → ℝ) {δ : ℝ} (hδ : 0 < δ)
    (hh : ∀ x, wedgeValue h x = max (wedgeValue f x) (wedgeValue g x)) :
    ∀ᶠ ε in positiveAtZero,
      frameCdf f ε r ξ b + frameCdf g ε r ξ b - 1 ≤ frameCdf h ε r ξ (fun i => b i + δ) := by
  filter_upwards [eventually_frame_labels f r ξ b hξ, eventually_frame_labels g r ξ b hξ,
    eventually_frame_labels h r ξ (fun i => b i + δ) hξ, eventually_rounding_small hδ]
    with ε hf hg hhL hsmall
  obtain ⟨jf, hlabelf⟩ := hf
  obtain ⟨jg, hlabelg⟩ := hg
  obtain ⟨jh, hlabelh⟩ := hhL
  let L := min (min (orderStart f ε) (orderStart g ε)) (orderStart h ε)
  apply le_of_tendsto_of_tendsto'
    (((orderBox_cdf_limit f ε r L ξ b jf hlabelf).add
      (orderBox_cdf_limit g ε r L ξ b jg hlabelg)).sub_const 1)
    (orderBox_cdf_limit h ε r L ξ _ jh hlabelh)
  intro n
  let μ := orderBoxLaw ε r n
  let : IsProbabilityMeasure μ := orderBoxLaw_probability ε r n
  let A := orderBoxEvent f ε r L ξ b
  let B := orderBoxEvent g ε r L ξ b
  let C := orderBoxEvent h ε r L ξ (fun i => b i + δ)
  change μ.real A + μ.real B - 1 ≤ μ.real C
  have hi : A ∩ B ⊆ C := by
    intro s hs i
    have hcmp := orderBox_scaled_max f g h ε r L
      ((min_le_left _ _).trans (min_le_left _ _)) ((min_le_left _ _).trans (min_le_right _ _))
      (min_le_right _ _) hh s (ξ i)
    have hboth := max_le (hs.1 i) (hs.2 i)
    linarith only [hcmp, hboth, hsmall]
  have hu := measureReal_union_le (μ := μ) Aᶜ Bᶜ
  rw [← compl_inter, probReal_compl_eq_one_sub MeasurableSet.of_discrete,
    probReal_compl_eq_one_sub MeasurableSet.of_discrete,
    probReal_compl_eq_one_sub MeasurableSet.of_discrete] at hu
  have hle := measureReal_mono (μ := μ) hi
  linarith only [hu, hle]

private theorem order_positiveAtZero_neBot : positiveAtZero.NeBot := by
  unfold positiveAtZero TASEP.Positive
  exact comap_coe_neBot_of_le_principal inf_le_right

private theorem remove_threshold_slack {m : ℕ} (h : FiniteWedge) (r : Positive)
    (ξ : Fin m → ℝ) (hξ : StrictMono ξ) (b : Fin m → ℝ) (c : ℝ)
    (hle : ∀ δ : ℝ, 0 < δ → c ≤ mqrCdf h r ξ hξ (fun i => b i + δ)) :
    c ≤ mqrCdf h r ξ hξ b := by
  let : positiveAtZero.NeBot := order_positiveAtZero_neBot
  have hb : Tendsto (fun δ : Positive => fun i => b i + δ.val) positiveAtZero (𝓝 b) := by
    apply tendsto_pi_nhds.mpr
    intro i
    simpa only [positiveAtZero, add_zero] using packed_mesh_tendsto_zero.const_add (b i)
  exact le_of_tendsto_of_tendsto' tendsto_const_nhds
    (((continuous_mqrCdf_thresholds h r ξ hξ).tendsto b).comp hb)
    (fun δ => hle δ.val δ.property)

theorem mqrCdf_le_of_wedgeValue_le_of_inputs
    (h_tendsto_packedCdf_mqrCdf :
      ∀ {m : ℕ} (h : FiniteWedge) (r : TASEP.Positive)
        (ξ : Fin m → ℝ) (hξ : StrictMono ξ) (b : Fin m → ℝ),
        Tendsto (fun ε : TASEP.Positive =>
          TASEP.packedCdf (packedWedge h) ε r (fun i => ξ i - h.sites.max' h.nonempty) b)
          positiveAtZero (𝓝 (mqrCdf h r ξ hξ b)))
    {m : ℕ} (f g : FiniteWedge) (r : TASEP.Positive)
    (ξ : Fin m → ℝ) (hξ : StrictMono ξ) (b : Fin m → ℝ)
    (hfg : ∀ x, wedgeValue f x ≤ wedgeValue g x) :
    mqrCdf g r ξ hξ b ≤ mqrCdf f r ξ hξ b := by
  let : positiveAtZero.NeBot := order_positiveAtZero_neBot
  apply remove_threshold_slack f r ξ hξ b
  intro δ hδ
  exact le_of_tendsto_of_tendsto (h_tendsto_packedCdf_mqrCdf g r ξ hξ b)
    (h_tendsto_packedCdf_mqrCdf f r ξ hξ (fun i => b i + δ)) (frame_order f g r ξ hξ b hδ hfg)

theorem mqrCdf_max_wedge_bounds_of_inputs
    (h_tendsto_packedCdf_mqrCdf :
      ∀ {m : ℕ} (h : FiniteWedge) (r : TASEP.Positive)
        (ξ : Fin m → ℝ) (hξ : StrictMono ξ) (b : Fin m → ℝ),
        Tendsto (fun ε : TASEP.Positive =>
          TASEP.packedCdf (packedWedge h) ε r (fun i => ξ i - h.sites.max' h.nonempty) b)
          positiveAtZero (𝓝 (mqrCdf h r ξ hξ b)))
    {m : ℕ} (f g h : FiniteWedge) (r : TASEP.Positive)
    (ξ : Fin m → ℝ) (hξ : StrictMono ξ) (b : Fin m → ℝ)
    (hh : ∀ x, wedgeValue h x = max (wedgeValue f x) (wedgeValue g x)) :
    max 0 (mqrCdf f r ξ hξ b + mqrCdf g r ξ hξ b - 1) ≤ mqrCdf h r ξ hξ b ∧
      mqrCdf h r ξ hξ b ≤ min (mqrCdf f r ξ hξ b) (mqrCdf g r ξ hξ b) := by
  let : positiveAtZero.NeBot := order_positiveAtZero_neBot
  refine ⟨max_le ?_ ?_, le_min ?_ ?_⟩
  · exact le_of_tendsto_of_tendsto' tendsto_const_nhds
      (h_tendsto_packedCdf_mqrCdf h r ξ hξ b) (fun _ => measureReal_nonneg)
  · apply remove_threshold_slack h r ξ hξ b
    intro δ hδ
    exact le_of_tendsto_of_tendsto
      (((h_tendsto_packedCdf_mqrCdf f r ξ hξ b).add (h_tendsto_packedCdf_mqrCdf g r ξ hξ b)).sub_const 1)
      (h_tendsto_packedCdf_mqrCdf h r ξ hξ _) (frame_max_lower f g h r ξ hξ b hδ hh)
  · exact mqrCdf_le_of_wedgeValue_le_of_inputs h_tendsto_packedCdf_mqrCdf f h r ξ hξ b
      (fun x => (le_max_left _ _).trans_eq (hh x).symm)
  · exact mqrCdf_le_of_wedgeValue_le_of_inputs h_tendsto_packedCdf_mqrCdf g h r ξ hξ b
      (fun x => (le_max_right _ _).trans_eq (hh x).symm)

end KPZDirectedLandscape.KPZFixedPoint
