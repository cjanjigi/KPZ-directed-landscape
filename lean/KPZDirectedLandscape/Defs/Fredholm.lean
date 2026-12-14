module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Distributions.Gaussian.Real

/-! MQR's KPZ fixed point transition formula for finite wedges and the equivalent
scattering form used in landscape.tex lines 666–707. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal

namespace KPZDirectedLandscape

/-- A real height at each site of a finite nonempty support, with height `−∞` elsewhere
(landscape.tex lines 225–229). -/
structure FiniteWedge where
  sites : Finset ℝ
  nonempty : sites.Nonempty
  height : sites → ℝ

/-- The Brownian variance accumulated between a grid point and the previous point on
its side of zero, with zero included as the origin (landscape.tex lines 214 and 695–703,
MQR (3.11)). -/
noncomputable def gridIncrementVariance (J : Finset ℝ) (x : J) : ℝ≥0 := by
  classical
  exact Real.toNNReal (2 * (|(x : ℝ)| -
    (insert (0 : ℝ) ((J.filter fun y => 0 < (x : ℝ) * y ∧ |y| < |(x : ℝ)|).image abs)).max'
      (Finset.insert_nonempty _ _)))

/-- The independent Gaussian increments on the finite grid on each side of zero
(landscape.tex lines 214 and 695–703, MQR (3.11)). -/
noncomputable def gridGaussian (J : Finset ℝ) : Measure (J → ℝ) :=
  Measure.pi fun x => gaussianReal 0 (gridIncrementVariance J x)

/-- A sampled Brownian height on the two-sided grid, obtained by adding the increments
on the segment from zero to the site (landscape.tex lines 214 and 695–703). -/
noncomputable def gridBrownian (J : Finset ℝ) (w : J → ℝ) (x : J) : ℝ := by
  classical
  exact ∑ y : J, if 0 < (x : ℝ) * y ∧ |(y : ℝ)| ≤ |(x : ℝ)| then w y else 0

/-- A parameterization of the upward Airy rays in MQR (3.10)
(landscape.tex lines 695–701). -/
noncomputable def airyRay (u : ℝ) : ℂ :=
  ((|u| / 2 : ℝ) : ℂ) + Complex.I * ((Real.sqrt 3 / 2 * u : ℝ) : ℂ)

/-- The tangent of the upward Airy rays away from the single corner
(landscape.tex lines 695–701, MQR (3.10)). -/
noncomputable def airyRayTangent (u : ℝ) : ℂ :=
  (if u < 0 then -(1 : ℂ) / 2 else 1 / 2) + Complex.I * ((Real.sqrt 3 / 2 : ℝ) : ℂ)

/-- The parameterized free Airy integrand in MQR (3.10)
(landscape.tex lines 695–701). -/
noncomputable def airyIntegrand (r : Set.Ioi (0 : ℝ)) (x z v u : ℝ) : ℂ :=
  Complex.exp ((r : ℝ) * airyRay u ^ 3 / 3 +
    x * airyRay u ^ 2 + (z - v) * airyRay u) * airyRayTangent u / (2 * Real.pi * Complex.I)

/-- The real free Airy kernel, MQR (3.10) (landscape.tex lines 695–701). -/
noncomputable def airyKernel (r : Set.Ioi (0 : ℝ)) (x z v : ℝ) : ℝ :=
  (∫ u : ℝ, airyIntegrand r x z v u).re

/-- Distance along the chosen half-line, using the split at zero
(landscape.tex line 703, MQR (4.5)). -/
def sideDistance (left : Bool) (x : ℝ) : ℝ := if left then -x else x

/-- The contribution to the Airy integrand of a specified first hit
(landscape.tex lines 695–703, MQR (3.11)). -/
noncomputable def hittingAiryIntegrand (h : FiniteWedge) (left : Bool)
    (r : Set.Ioi (0 : ℝ)) (x z v : ℝ) (i : h.sites) (w : h.sites → ℝ) : ℝ := by
  classical
  let time := fun i : h.sites => sideDistance left i
  let X := fun j => z + gridBrownian h.sites w j
  exact if 0 ≤ time i ∧ X i ≤ h.height i ∧
        (∀ j : h.sites, 0 ≤ time j → time j < time i → h.height j < X j)
    then airyKernel r (x - time i) (X i) v else 0

/-- MQR's Brownian first-hit Airy kernel (3.11) for a finite set of heights on the chosen
half-line (landscape.tex lines 695–703). -/
noncomputable def hittingAiryKernel (h : FiniteWedge) (left : Bool)
    (r : Set.Ioi (0 : ℝ)) (x z v : ℝ) : ℝ :=
  ∑ i : h.sites, ∫ w, hittingAiryIntegrand h left r x z v i w ∂gridGaussian h.sites

/-- The variance-`2r` heat kernel at strictly positive duration
(landscape.tex lines 674 and 681–683). -/
noncomputable def heatKernel (r : Set.Ioi (0 : ℝ)) (v w : ℝ) : ℝ :=
  Real.exp (-((v - w) ^ 2) / (4 * r.val)) / Real.sqrt (4 * Real.pi * r.val)

/-- The ordered negative heat contribution in the extended kernel
(landscape.tex lines 681–683 and 695, MQR (4.5)). -/
noncomputable def orderedHeat {m : ℕ} (ξ : Fin m → ℝ) (hξ : StrictMono ξ)
    (i j : Fin m) (v w : ℝ) : ℝ :=
  if hij : i < j then heatKernel ⟨ξ j - ξ i, sub_pos.mpr (hξ hij)⟩ v w else 0

/-- The common-height integrand in MQR (4.5), split at zero
(landscape.tex lines 695–703). -/
noncomputable def mqrHeightIntegrand {m : ℕ} (h : FiniteWedge) (r : Set.Ioi (0 : ℝ))
    (ξ : Fin m → ℝ) (u v : Fin m × ℝ) (z : ℝ) : ℝ :=
  let left := hittingAiryKernel h true r (-ξ u.1) z u.2
  let right := hittingAiryKernel h false r (ξ v.1) z v.2
  left * airyKernel r (ξ v.1) z v.2 + airyKernel r (-ξ u.1) z u.2 * right - left * right

/-- MQR's extended kernel (4.5), split at zero. The three products are the
left-hit, right-hit and both-hit terms (landscape.tex lines 695–705). -/
noncomputable def mqrExtendedKernel {m : ℕ} (h : FiniteWedge) (r : Set.Ioi (0 : ℝ))
    (ξ : Fin m → ℝ) (hξ : StrictMono ξ) (u v : Fin m × ℝ) : ℝ :=
  (∫ z : ℝ, mqrHeightIntegrand h r ξ u v z) - orderedHeat ξ hξ u.1 v.1 u.2 v.2

/-- Counting times Lebesgue measure, restricted to the disjoint half-lines above the
observation thresholds (landscape.tex lines 668–674, MQR (4.7)). -/
noncomputable def fredholmMeasure {m : ℕ} (b : Fin m → ℝ) : Measure (Fin m × ℝ) :=
  (Measure.count.prod volume).restrict {v | b v.1 < v.2}

/-- The product measure on the order-`k` threshold domain
(landscape.tex lines 685–691, MQR (A.1)). -/
noncomputable def fredholmMinorMeasure {m : ℕ} (b : Fin m → ℝ) (k : ℕ) :
    Measure (Fin k → Fin m × ℝ) :=
  Measure.pi (fun _ : Fin k => fredholmMeasure b)

/-- The order-`k` determinant integrand (landscape.tex lines 685–691, MQR (A.1)). -/
noncomputable def fredholmMinor {m : ℕ}
    (Q : (Fin m × ℝ) → (Fin m × ℝ) → ℝ) {k : ℕ} (z : Fin k → Fin m × ℝ) : ℝ :=
  (Matrix.of fun i j => Q (z i) (z j)).det

/-- A Fredholm series term of an absolutely integrable minor, with the sign for
`det(I − Q)` (landscape.tex lines 685–691, MQR (A.1)). -/
noncomputable def fredholmTerm {m : ℕ} (b : Fin m → ℝ)
    (Q : (Fin m × ℝ) → (Fin m × ℝ) → ℝ) (k : ℕ)
    (_hQ : Integrable (fredholmMinor Q) (fredholmMinorMeasure b k)) : ℝ :=
  (-1 : ℝ) ^ k / (k.factorial : ℝ) * ∫ z, fredholmMinor Q z ∂fredholmMinorMeasure b k

/-- MQR's transition CDF (4.7), specialized to finite wedges, as its Fredholm series (A.1).
The polynomial conjugation (4.6) cancels in each determinant. The finite-wedge comparison
certifies absolute integrability and summability for all these inputs
(landscape.tex lines 668–674 and 685–705). -/
noncomputable def mqrCdf {m : ℕ} (h : FiniteWedge) (r : Set.Ioi (0 : ℝ))
    (ξ : Fin m → ℝ) (hξ : StrictMono ξ) (b : Fin m → ℝ) : ℝ :=
  ∑' k : ℕ, (-1 : ℝ) ^ k / (k.factorial : ℝ) *
    ∫ z, fredholmMinor (mqrExtendedKernel h r ξ hξ) z ∂fredholmMinorMeasure b k

/-- The CDF as the series of certified terms (landscape.tex lines 685–705, MQR (A.1)). -/
theorem mqrCdf_eq_tsum_fredholmTerm {m : ℕ} (h : FiniteWedge) (r : Set.Ioi (0 : ℝ))
    (ξ : Fin m → ℝ) (hξ : StrictMono ξ) (b : Fin m → ℝ)
    (hmqr : ∀ k, Integrable (fredholmMinor (mqrExtendedKernel h r ξ hξ))
      (fredholmMinorMeasure b k)) :
    mqrCdf h r ξ hξ b = ∑' k, fredholmTerm b (mqrExtendedKernel h r ξ hξ) k (hmqr k) :=
  rfl

/-- A symmetric grid radius containing the wedge support (landscape.tex lines 695–703). -/
noncomputable def wedgeRadius (h : FiniteWedge) : ℝ := by
  classical
  exact (insert (0 : ℝ) (h.sites.image abs)).max' (Finset.insert_nonempty _ _)

/-- The observed wedge sites and the two Brownian terminal sites
(landscape.tex lines 695–703). -/
noncomputable def wedgeGrid (h : FiniteWedge) : Finset ℝ := by
  classical
  exact insert (-wedgeRadius h) (insert (wedgeRadius h) h.sites)

/-- The open right half-plane for the weighted hitting transform
(landscape.tex lines 632–640). -/
abbrev RightHalfPlane := {z : ℂ // 0 < z.re}

/-- The finite-grid integrand of the weighted Brownian hitting transform
(landscape.tex lines 412–415, 632–640 and 695–703). -/
noncomputable def wedgeTransformIntegrand (h : FiniteWedge) (lam mu : RightHalfPlane)
    (z : ℝ) (w : wedgeGrid h → ℝ) : ℂ := by
  classical
  let R := wedgeRadius h
  let J := wedgeGrid h
  let X := fun (x : J) => z + gridBrownian J w x
  exact
    if ∃ i : h.sites, X ⟨i, by simp [J, wedgeGrid, i.property]⟩ ≤ h.height i
    then Complex.exp ((lam : ℂ) * X ⟨-R, by simp [J, R, wedgeGrid]⟩ +
      (mu : ℂ) * X ⟨R, by simp [J, R, wedgeGrid]⟩ - R * ((lam : ℂ) ^ 2 + (mu : ℂ) ^ 2))
    else 0

/-- The Brownian Lebesgue hitting transform for finite wedges on the two open right
half-planes (landscape.tex lines 632–640 and 695–703). -/
noncomputable def wedgeTransform (h : FiniteWedge) (lam mu : RightHalfPlane) : ℂ :=
  ∫ z : ℝ, ∫ w, wedgeTransformIntegrand h lam mu z w ∂gridGaussian (wedgeGrid h)

/-- The upward contour used in the paper (landscape.tex lines 626–630). -/
noncomputable def scatterContour (u : ℝ) : RightHalfPlane :=
  ⟨(Real.sqrt (1 + u ^ 2) : ℂ) + Complex.I * u, by
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_im, zero_mul, mul_zero, sub_zero, add_zero]
    exact Real.sqrt_pos.2 (by positivity)⟩

/-- Its tangent for parameterized contour integration (landscape.tex lines 626–630). -/
noncomputable def scatterTangent (u : ℝ) : ℂ :=
  ((u / Real.sqrt (1 + u ^ 2) : ℝ) : ℂ) + Complex.I

/-- The double-contour integrand of the finite-wedge scattering kernel
(landscape.tex lines 674–683). -/
noncomputable def wedgeScatterIntegrand {m : ℕ} (h : FiniteWedge) (r : Set.Ioi (0 : ℝ))
    (ξ : Fin m → ℝ) (u v : Fin m × ℝ) (a b : ℝ) : ℂ :=
  let lam := scatterContour a
  let mu := scatterContour b
  Complex.exp ((r : ℝ) * ((lam : ℂ) ^ 3 + (mu : ℂ) ^ 3) / 3 -
    ξ u.1 * (lam : ℂ) ^ 2 + ξ v.1 * (mu : ℂ) ^ 2 - u.2 * (lam : ℂ) - v.2 * (mu : ℂ)) *
    wedgeTransform h lam mu * scatterTangent a * scatterTangent b /
      (2 * Real.pi * Complex.I) ^ 2

/-- The paper's scattering kernel minus the ordered heat term, for a finite wedge
(landscape.tex lines 674–683). -/
noncomputable def wedgeScatterKernel {m : ℕ} (h : FiniteWedge) (r : Set.Ioi (0 : ℝ))
    (ξ : Fin m → ℝ) (hξ : StrictMono ξ) (u v : Fin m × ℝ) : ℝ :=
  (∫ a : ℝ, ∫ b : ℝ, wedgeScatterIntegrand h r ξ u v a b).re -
    orderedHeat ξ hξ u.1 v.1 u.2 v.2

end KPZDirectedLandscape
