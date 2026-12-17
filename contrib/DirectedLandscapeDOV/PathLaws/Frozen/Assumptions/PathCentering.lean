module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.CompactOpen

@[expose] public section

namespace PathLaws

noncomputable def centeredPath :
    ∀ {s t : ℝ}, (h : s < t) →
      C(↥(Set.Icc s t), ℝ) → C(↥(Set.Icc s t), ℝ) :=
  fun {s t} h X =>
    ⟨fun u => X u - ((t - u.1) / (t - s) * X ⟨s, le_rfl, h.le⟩ +
      (u.1 - s) / (t - s) * X ⟨t, h.le, le_rfl⟩), by fun_prop⟩

end PathLaws

end
