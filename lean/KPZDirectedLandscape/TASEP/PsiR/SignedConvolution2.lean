module

public import KPZDirectedLandscape.TASEP.PsiR.Defs
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
import KPZDirectedLandscape.TASEP.PsiR.SignedConvolution
import Mathlib.Data.Int.Interval

/-! The signed-time semigroup identity for R, with a finite interval of intermediate sites. -/

public section

open scoped BigOperators

namespace KPZDirectedLandscape.TASEP

private theorem rKernel_zero_of_lt (t : ℝ) {x y : ℤ} (h : x < y) : rKernel t x y = 0 := by
  rw [rKernel, poissonCoeff, ite_eq_right (by omega), mul_zero]

private theorem rKernel_mul_eq (s t : ℝ) (x y z : ℤ) :
    rKernel s x z * rKernel t z y =
      (2 : ℝ) ^ (y - x) * (poissonCoeff s (x - z) * poissonCoeff t (z - y)) := by
  rw [rKernel, rKernel, mul_mul_mul_comm, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0),
    show (z - x) + (y - z) = y - x by omega]

theorem hasSum_rKernel_mul (s t : ℝ) (x y : ℤ) :
    HasSum (fun z : ℤ => rKernel s x z * rKernel t z y) (rKernel (s + t) x y) := by
  have hs : HasSum (fun z : ℤ => rKernel s x z * rKernel t z y)
      (∑ z ∈ Finset.Icc y x, rKernel s x z * rKernel t z y) := by
    refine hasSum_sum_of_ne_finset_zero ?_
    intro z hz
    rw [Finset.mem_Icc] at hz
    rcases not_and_or.mp hz with hl | hr
    · rw [rKernel_zero_of_lt t (by omega : z < y), mul_zero]
    · rw [rKernel_zero_of_lt s (by omega : x < z), zero_mul]
  convert hs using 1
  by_cases hxy : y ≤ x
  · let n := (x - y).toNat
    have hn : (n : ℤ) = x - y := Int.toNat_of_nonneg (by omega)
    rw [rKernel, ← hn, ← poissonCoeff_sum_mul_nat]
    simp_rw [rKernel_mul_eq, ← Finset.mul_sum]
    congr 1
    refine Finset.sum_bij (fun j _ => y + (j : ℤ)) ?_ ?_ ?_ ?_
    · intro j hj
      rw [Finset.mem_range] at hj
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · intro j _ i _ h
      omega
    · intro z hz
      obtain ⟨hl, hr⟩ := Finset.mem_Icc.mp hz
      have hzcast : ((z - y).toNat : ℤ) = z - y := Int.toNat_of_nonneg (by omega)
      exact ⟨(z - y).toNat, Finset.mem_range.mpr (by omega), by omega⟩
    · intro j hj
      have hj' : j ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
      rw [Nat.cast_sub hj']
      congr 2 <;> omega
  · rw [rKernel_zero_of_lt (s + t) (by omega : x < y),
      Finset.Icc_eq_empty_of_lt (by omega : x < y), Finset.sum_empty]

end KPZDirectedLandscape.TASEP
