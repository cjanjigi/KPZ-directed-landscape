# Lean landing guards

Run from the Lean package (`lean/`) with its pinned toolchain and built Mathlib dependencies.

```sh
bash scripts/guards/static_checks.sh "$PWD"
python3 -B scripts/guards/axiom_sweep.py --full
python3 -B -m unittest discover -s scripts/guards/tests
```

The static checks cover the module layout, dependency imports, duplicate declarations, forbidden
Lean constructs, and the frozen-anchor manifest. The bootstrap manifest authorizes zero draft
proofs. The axiom sweep checks every compiled constant, including private declarations, against
`propext`, `Classical.choice`, and `Quot.sound`.

`land_static.sh --base REF` runs the static layers from a trusted Git revision. The inherited
`kernel_replay.py --full` also supports `--changed REF`, as does the axiom sweep. The archived
mutation fixtures with `BASE=comparator` use the Comparator sources in FPP-fluctuations.
