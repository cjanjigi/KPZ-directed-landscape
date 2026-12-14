module

public import KPZDirectedLandscape.TASEP.QPower.Defs
public import Mathlib.Topology.Algebra.InfiniteSum.Basic

/-! The two signed products of the geometric step and its inverse from MQR (2.8). -/

public section

namespace KPZDirectedLandscape.TASEP

private theorem qInv_left_cancellation (x y : ℤ) :
    2 * qPower 1 (x + 1) y - qPower 1 x y = qPower 0 x y := by
  by_cases h : y < x
  · have hs : y < x + 1 := by omega
    have hpow : (2 : ℝ) ^ (y - (x + 1)) = (2 : ℝ) ^ (y - x) / 2 := by
      rw [show y - (x + 1) = (y - x) - 1 by omega, zpow_sub₀ (by norm_num), zpow_one]
    rw [qPower_one, qPower_one, ite_eq_left hs, ite_eq_left h, hpow]
    simp only [qPower, ite_true, ite_eq_right (ne_of_gt h)]
    ring
  · by_cases he : x = y
    · subst y
      rw [qPower_one, qPower_one, ite_eq_left (by omega), ite_eq_right (lt_irrefl x)]
      simp only [qPower, ite_true]
      rw [show x - (x + 1) = -1 by omega]
      norm_num
    · rw [qPower_one, qPower_one, ite_eq_right (show ¬ y < x + 1 by omega), ite_eq_right h]
      simp only [qPower, ite_true, ite_eq_right he, mul_zero, sub_zero]

private theorem hasSum_qInv_left (x y : ℤ) :
    HasSum (fun z : ℤ => qInv x z * qPower 1 z y) (qPower 0 x y) := by
  let shift (z : ℤ) := if z = x + 1 then 2 * qPower 1 (x + 1) y else 0
  let diagonal (z : ℤ) := if z = x then qPower 1 x y else 0
  have hShift : Summable shift := (hasSum_ite_eq (x + 1) _).summable
  have hDiagonal : Summable diagonal := (hasSum_ite_eq x _).summable
  have hTsum : (∑' z, (shift z - diagonal z)) =
      2 * qPower 1 (x + 1) y - qPower 1 x y := by
    rw [hShift.tsum_sub hDiagonal, tsum_eq_single (x + 1), tsum_eq_single x]
    · simp [shift, diagonal]
    · intro z hz
      simp [diagonal, hz]
    · intro z hz
      simp [shift, hz]
  rw [← qInv_left_cancellation x y, ← hTsum]
  refine (hShift.sub hDiagonal).hasSum.congr_fun ?_
  intro z
  by_cases hs : z = x + 1
  · subst z
    have he : x + 1 ≠ x := by omega
    simp [qInv, shift, diagonal, he]
  · by_cases he : z = x
    · subst z
      simp [qInv, shift, diagonal, hs]
    · simp [qInv, shift, diagonal, hs, he]

private theorem qInv_reflect (x y : ℤ) : qInv (-y) (-x) = qInv x y := by
  simp only [qInv, show -x = -y + 1 ↔ y = x + 1 by omega,
    show -x = -y ↔ y = x by omega]

private theorem qPower_reflect (n : ℕ) (x y : ℤ) : qPower n (-y) (-x) = qPower n x y := by
  simp only [qPower, show -y = -x ↔ x = y by omega,
    show -y - -x = x - y by omega, show -x - -y = y - x by omega]

/-- The signed inverse cancels the one-step kernel on both sides. -/
theorem qInv_convolution (x y : ℤ) :
    HasSum (fun z : ℤ => qInv x z * qPower 1 z y) (qPower 0 x y) ∧
    HasSum (fun z : ℤ => qPower 1 x z * qInv z y) (qPower 0 x y) := by
  refine ⟨hasSum_qInv_left x y, ?_⟩
  let reflect : ℤ ≃ ℤ :=
    ⟨Neg.neg, Neg.neg, neg_neg, neg_neg⟩
  have h := reflect.hasSum_iff.mpr (hasSum_qInv_left (-y) (-x))
  rw [qPower_reflect] at h
  refine h.congr_fun ?_
  intro z
  change qPower 1 x z * qInv z y = qInv (-y) (-z) * qPower 1 (-z) (-x)
  rw [qInv_reflect, qPower_reflect, mul_comm]

end KPZDirectedLandscape.TASEP
