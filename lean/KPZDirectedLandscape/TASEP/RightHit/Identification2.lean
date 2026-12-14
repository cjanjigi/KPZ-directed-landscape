module

public import KPZDirectedLandscape.TASEP.RightHit.RightWalk
public import KPZDirectedLandscape.TASEP.Boundary.Degree
public import KPZDirectedLandscape.TASEP.Config.Coordinates
public import Mathlib.Data.Finset.Sort
public import Mathlib.Order.Interval.Finset.Fin
import KPZDirectedLandscape.TASEP.Boundary.Centers2
import KPZDirectedLandscape.TASEP.RightHit.Identification
import Mathlib.Data.List.OfFn
import Mathlib.Probability.ConditionalProbability

/-! MQR (2.19) at the allowed start time, with the first attempted jump at the first
listed particle barrier. The final barrier belongs to the walk list and is the terminal
parameter of the boundary polynomial. -/

public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators Classical ENNReal NNReal Topology

namespace KPZDirectedLandscape.TASEP

/-- For a start below or at the first barrier, first hitting at level `j` is the weighted
boundary mode for the remaining levels. -/
theorem right_hit_boundary {N : ℕ} (y : Config N) (n j : Fin N) (hj : j ≤ n)
    (l : Fin (n.val - j.val + 1)) (z : ℤ)
    (hz : z ≤ y.val ⟨n.val - l.val, by omega⟩) :
    let r : Fin N := ⟨n.val - l.val, by omega⟩
    rightFirstHitAtLast
      (List.ofFn (fun k : Fin (r.val - j.val + 1) => y.val ⟨r.val - k.val, by omega⟩)) z =
      (2 : ℝ) ^ z * boundaryPolynomial ((Finset.Ioc j r).sort (· ≥ ·) |>.map y.val) (y.val j) z := by
  dsimp only
  let r : Fin N := ⟨n.val - l.val, by omega⟩
  let site (k : Fin (r.val - j.val + 1)) : ℤ := y.val ⟨r.val - k.val, by omega⟩
  let centers := (Finset.Ioc j r).sort (· ≥ ·) |>.map y.val
  change rightFirstHitAtLast (List.ofFn site) z = (2 : ℝ) ^ z * boundaryPolynomial centers (y.val j) z
  have hjr : j.val ≤ r.val := by
    change j.val ≤ n.val at hj
    change j.val ≤ n.val - l.val
    have := l.isLt
    omega
  have hlast : site (Fin.last _) = y.val j := by
    apply congrArg y.val
    apply Fin.ext
    change r.val - (r.val - j.val) = j.val
    omega
  have hlist : List.ofFn site = centers ++ [y.val j] := by
    rw [List.ofFn_succ', List.concat_eq_append, hlast]
    have hcenters := boundary_particle_centers_eq_ofFn y r j
    exact congrArg (· ++ [y.val j]) hcenters.symm
  have horder : (List.ofFn site).Pairwise (· < ·) := by
    rw [List.pairwise_ofFn]
    intro a b hab
    apply y.property
    change r.val - b.val < r.val - a.val
    change a.val < b.val at hab
    have := b.isLt
    omega
  have hstart : z ≤ (List.ofFn site).headD (y.val j) := by
    rw [List.ofFn_succ]
    exact hz
  rw [hlist] at horder hstart ⊢
  exact right_hit_boundary_of_list centers (y.val j) horder z hstart

end KPZDirectedLandscape.TASEP
