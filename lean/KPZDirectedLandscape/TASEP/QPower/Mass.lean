module

public import KPZDirectedLandscape.TASEP.QPower.Defs
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Analysis.SpecificLimits.Basic

/-! Total mass of one step of the strictly descending geometric walk. -/

public section

namespace KPZDirectedLandscape.TASEP

theorem hasSum_qPower_one (x : ℤ) : HasSum (fun y : ℤ => qPower 1 x y) 1 := by
  let site (k : ℕ) : ℤ := x - ((k : ℤ) + 1)
  have hinj : Function.Injective site := by
    intro k l h
    change x - ((k : ℤ) + 1) = x - ((l : ℤ) + 1) at h
    omega
  refine (hinj.hasSum_iff ?_).mp ((hasSum_geometric_two' 1).congr_fun ?_)
  · intro y hy
    rw [qPower_one, ite_eq_right]
    intro h
    apply hy
    refine ⟨(x - y - 1).toNat, ?_⟩
    change x - (((x - y - 1).toNat : ℤ) + 1) = y
    rw [Int.toNat_of_nonneg (by omega)]
    omega
  · intro k
    change qPower 1 x (site k) = (1 : ℝ) / 2 / 2 ^ k
    have hk : site k < x := by
      dsimp [site]
      omega
    have hExponent : site k - x = -(((k + 1 : ℕ) : ℤ)) := by
      dsimp [site]
      omega
    rw [qPower_one, ite_eq_left hk, hExponent,
      zpow_neg, zpow_natCast, pow_succ', ← one_div, div_mul_eq_div_div]

end KPZDirectedLandscape.TASEP
