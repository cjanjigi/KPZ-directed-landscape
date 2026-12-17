module

public import Mathlib
public import PathLaws.Frozen.KM.OCYEnsemble.PositiveTime
public import PathLaws.Frozen.KM.OCYEnsemble.EnsemblePaths

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ContDiff

namespace PathLaws.Polymer.OCY

def elementary_transform (N : ℕ) (i : Fin N)
    (η ξ : EnsemblePaths N) : Prop :=
  ∀ t : PositiveTime,
    IntegrableOn (fun s : PositiveTime => Real.exp (η i.succ s - η i.castSucc s))
      (Set.Iic t) (volume.comap (Subtype.val : PositiveTime → ℝ)) ∧
    0 < (∫ s in Set.Iic t, Real.exp (η i.succ s - η i.castSucc s)
      ∂(volume.comap (Subtype.val : PositiveTime → ℝ))) ∧
    ∀ j : Fin (N + 1),
      ξ j t = η j t +
        Real.log (∫ s in Set.Iic t, Real.exp (η i.succ s - η i.castSucc s)
          ∂(volume.comap (Subtype.val : PositiveTime → ℝ))) *
        ((Pi.single i.castSucc 1 : Fin (N + 1) → ℝ) j -
          (Pi.single i.succ 1 : Fin (N + 1) → ℝ) j)

end PathLaws.Polymer.OCY

end
