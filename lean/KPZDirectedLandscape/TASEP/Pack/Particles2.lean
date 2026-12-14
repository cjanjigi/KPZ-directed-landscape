module

public import KPZDirectedLandscape.TASEP.Config.Coordinates
public import Mathlib.Data.Finset.Sort
import Mathlib.Probability.Notation

/-!
# Labels of finite particle configurations

Labels enumerate each finite site set from right to left, including the
empty configuration.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators Classical ENNReal NNReal Topology

namespace KPZDirectedLandscape.TASEP

/-- Label a finite site set in decreasing spatial order. -/
noncomputable def configOfSites (s : Finset ℤ) : Config s.card :=
  ⟨fun i => s.orderEmbOfFin rfl i.rev, (s.orderEmbOfFin rfl).strictMono.comp_strictAnti Fin.rev_strictAnti⟩

theorem range_configOfSites (s : Finset ℤ) : Set.range (configOfSites s).val = (s : Set ℤ) := by
  change Set.range (s.orderEmbOfFin rfl ∘ Fin.rev) = (s : Set ℤ)
  rw [Fin.rev_surjective.range_comp, Finset.range_orderEmbOfFin]

theorem configOfSites_mem (s : Finset ℤ) (i : Fin s.card) : (configOfSites s).val i ∈ s := by
  have hi := Set.mem_range_self (f := (configOfSites s).val) i
  rw [range_configOfSites] at hi
  exact hi

end KPZDirectedLandscape.TASEP
