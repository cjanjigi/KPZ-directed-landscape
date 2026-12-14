# Provenance of the guards

## KPZ-directed-landscape

Ported from FPP-fluctuations `landscape@79349391c8baa7e45a90c2cf71848d6476566007`.
The import guard permits the project's own modules, narrow Mathlib modules, and core Init/Std.
The Comparator registry is empty. The Python tests use synthetic entries to exercise the
exception machinery retained from FPP-fluctuations.

## FPP-fluctuations campaign (2026-12-13)

Ported from the tip of the ss-lean campaign branch (`/home/scott/data/ss-lean/wt/_integration/lean/scripts`, commit `c0b5926`,
11 December 2026): `guards/`, `freeze/`, `checkers/` (the statement checker, see the last section). Not ported: `hq/` (the HQ
generator of ss-lean) and the later hardening of the im-lean campaign (`/home/scott/data/im-lean/repo/lean/scripts/guards`:
`lean_mask.py`, `check_library_syntax.py`, `library_parser.lean.txt`, `library_attestation.lean.txt`, `comparator_axioms.py`,
described in its `scripts/ORCH-CHANGES.md`, entries libmask, libmask2, libmask3); that port is an open decision.

Changes for this campaign:

- `check_imports.py`: the allowed imports are `Mathlib.*` modules, `IsotropicVariance.*` modules of the pinned package FPPVariance,
  the package's own `FPPFluctuations.*` and core `Init`/`Std`. `FORBIDDEN_UMBRELLAS = {Mathlib, IsotropicVariance}` (bare
  `import Mathlib` / `import IsotropicVariance`); `META_ROOTS = {Lean, Qq, Lake}` (reported as `forbidden-meta-import`);
  `FORBIDDEN_ROOTS` = FPPVariance's other libraries (`CurvatureVariance`, `Audit`, `docs`) and the direct roots of Mathlib's
  transitive packages (`Batteries`, `Aesop`, `Plausible`, `LeanSearchClient`, `ImportGraph`, `ProofWidgets`, `Cli`). ss-lean allowed
  direct `Batteries` imports; this campaign refuses them (remove the root from the set by a `--policy` change to admit it).
  Tests (`tests/test_check_imports.py`): the fixture packages are now Mathlib, FPPVariance (libraries `CurvatureVariance`,
  `IsotropicVariance`, `Audit`), Batteries and Aesop.
- The initial port left `COMPARATOR_CHALLENGES` empty. P5 enables the two fixed Challenges as recorded below.
- Mutations: `import_algsuperdiff_umbrella` became `import_isotropicvariance_umbrella`; `import_homogenization_umbrella`,
  `import_mined_library` and `import_subdiffusive_library` were replaced by `import_curvaturevariance_library`,
  `import_audit_library`, `import_batteries_direct` and `import_lake`.
- `lean/frozen-anchors.json`: the bootstrap manifest (`DRAFT`, no anchors), byte-identical to ss-lean's at its P0. The source
  (`paper/growth.tex`, pinned in `paper/PIN.md`) is named in every anchor's `source` once anchors exist; the bootstrap form has no
  field for it (`check_frozen_anchors.is_bootstrap_manifest` accepts exactly the four keys).

The ss-lean provenance below includes the P5 restoration for this campaign.

Ported on 2026-12-03 (P0) from the finished drift campaign (`/home/scott/data/drift-lean/repo/lean/scripts/guards`,
commit `d432fc42e` of its `lean-campaign`), whose suite was audited independently and carried 450,000 landed lines.
The archived lexers and replay fixtures go back to the drift campaign's archived guards.

Replaced by the installed `lean-orchestrator` skill's newer generic versions:

- `check_frozen_anchors.py`: accepts `abbrev` and `structure` definition anchors and seal bodies `by exact
  Provider.export x y z` (explicit binders in order, one line, distinct names, no `simpa using`), which the drift
  campaign added as extensions (drift PIPELINE-FINDINGS 9, 19, 29). Its Comparator exception reads
  `comparator.json` files.
- `check_duplicate_names.py`: reads every `.lean` file below the package root (`.lake` and hidden directories
  excluded), not only the library directory.

Changes for this campaign:

- P5 restores the Comparator exception for `WhiteNoise` and `Poisson`. `common.py` pins both Challenge paths and
  theorem names and derives the six module exclusions for sweep and replay. The port restores
  `comparator_axioms.py`, the per-Solution build and axiom check in `nightly.sh`, both Comparator test files, and
  all 31 Comparator mutation fixtures from drift. The mutation control uses this campaign's Challenges.
  The frozen checker uses drift's single-span authorization. The duplicate-name scan keeps its package-wide
  scope with an exception for the six fixed sources, which intentionally repeat declarations across standalone
  Challenges and Solution environments.
- `lint_forbidden.py`: the drift-only ban of the token `EuclideanSpace` is removed (the ABK library `Algsuperdiff`
  that this campaign builds on uses `EuclideanSpace` in 71 files), with its two fixtures and two mutations.
- `check_imports.py`: refused roots are the mined libraries (`IsotropicDrift`, `SubdiffusiveProcess`,
  `SubdiffusiveProcessAudit`) and the dependencies' audit and documentation libraries (`Audit`,
  `SuperdiffusionAudit`, `MarkovProcessDocs`, `docs`); refused umbrellas are `Mathlib`, `Homogenization` and
  `Algsuperdiff`. `MarkovProcess` (umbrella) stays allowed because the campaign base module imports it.
- Bootstrap manifest (`check_frozen_anchors.is_bootstrap_manifest`, used by `lint_forbidden`): before the first freeze
  the manifest is `{"schema_version": 1, "manifest_state": "DRAFT", "seal_limits": …, "anchors": []}`. It authorizes
  nothing; any anchor still requires `AUTHOR_APPROVED`, and an `AUTHOR_APPROVED` manifest must still be nonempty.
  Tests: `tests/test_bootstrap_manifest.py`. (Drift finding 10: the upstream checker rejects an empty manifest.)
- Mutations renamed for the new roots: `import_mined_library` (IsotropicDrift), `import_subdiffusive_library`,
  `import_algsuperdiff_umbrella`.

Other scripts ported with the guards:

- `scripts/hq/update_hq.py` (and `node_status.py`, tests): the HQ block now lives in the repository's top-level
  `README.md` (the campaign HQ, default `--readme`: README.md at the top of the git repository) between the markers
  `<!-- HQ:BEGIN -->` and `<!-- HQ:END -->`; the block opens with `## Status`, its sections are one level lower, the
  growth-plot links point into `lean/hq/`, and the drift-specific wording (section ranges, the fixed prover limit
  22, the Sonnet fallback note, "three main theorems") is gone; the prover limit is read from `status.json`.
  Everything outside the markers is kept byte for byte (`tests/test_update_hq.py`, class `RootReadme`).
- `scripts/freeze/` (`freeze.py`, `freeze_ns.py`, `freeze2.py`, `abi_check.py`): copied from the drift
  campaign (`freeze.py` from its `bin/freeze/`, the others from `lean/scripts/freeze/`). They read the library
  name from their SPEC file. `freeze.py` expects the draft's declarations after a `variable {d : ℕ}` line (its stage file, which drift wrote to a session scratchpad, now goes to `.lake/freeze/` like the others);
  `freeze_ns.py` handles nested namespaces and section variables and is the one to use.
  Freeze F1 (2026-12-03): `freeze_split.py` (new) is stage 1 for drafts already split one declaration per `module`
  file (the F1 format): it copies each declaration byte for byte, re-points the draft-module imports and adds the
  markers and the provider slot; `--check` compares every declaration block with its draft. `freeze2.py` and
  `abi_check.py` render `repr` at width 10^9 instead of `reprStr` (width 120), which is quadratic and did not finish
  on a 180k-node type; the whitespace-collapsing normal form makes the two renderings hash identically
  (PIPELINE-FINDINGS 16).
  Freeze F2 (2026-12-03): `freeze_split.py` takes an earlier batch through `prior` (name: frozen module, as for
  `freeze2.py`) and `prior_imports` (that batch's draft module: name), re-points those imports to the frozen modules
  and reads their definition closures from the manifest; `extra_imports` (name: modules) adds frame-only imports
  where a split draft lacks an instance that its batch's single-file draft has in scope, listed in the SPEC
  (PIPELINE-FINDINGS 17).

Fixed after the bootstrap (P0, 2026-12-03; PIPELINE-FINDINGS 11):

- `axiom_sweep.lean.txt`, `replay_exact.lean.txt`: the environment is imported without the IR files (`closureArts`:
  `ImportArtifacts` with the three `.olean` parts and no `.ir.sig`/`.ir`, closure walked over the source headers).
  The default loader maps five files per module and this campaign's closure (about 14,500 modules) exceeded
  `vm.max_map_count` = 65530 ("failed to read file …olean.private"); now about 50,000 maps, 9 GB, 6 s per import.
  The 64 mutations pass with the new drivers.

Statement checker (2026-12-03; PIPELINE-FINDINGS 15): `scripts/checkers/` holds `stmt_check.py`, `axiom_check.py`,
the driver and the tests, copied from the installed `lean-orchestrator` skill (`LeanAutoformalizationSkills`
`bfcd045`, the copy in `bin/checkers/`). Changes: the driver imports without IR (`closureArts`, as the guard drivers);
a draft whose imports are all modules is compiled as a module (`--setup` with `isModule`, `public section ` at the
end of the header, both found by the driver's new `headerOf` mode); the driver is stored as
`StmtCheckDriver.lean.txt` (the lint refuses a non-module `.lean` file below the package) and its pinned SHA-256 is
updated; the tests find the script one directory up. The checker refuses to run from inside a candidate: run the
installed copy in `bin/checkers/`, refreshed from this directory after the packet lands.
