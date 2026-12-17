module

public import PathLaws.Frozen.KH.Queues.PinnedPath

@[expose] public section


namespace PathLaws.Queues

instance pinnedPathCoeFun : CoeFun PinnedPath (fun _ => ℝ → ℝ) :=
  ⟨fun f => f.1⟩

end PathLaws.Queues

end
