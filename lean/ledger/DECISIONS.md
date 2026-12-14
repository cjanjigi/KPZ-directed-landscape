# Decisions

## D-K2

Freeze of the directed-landscape definitions. Approved by Scott Armstrong on 2026-12-14.

- Approved code: the declarations of the three files below, as they stood at commit `4437eec` (the definitions of the
  field space, the predicate `IsDLLaw` and the MQR Fredholm distribution function, with their auxiliary definitions):
  - `lean/KPZDirectedLandscape/Defs/Field.lean` at `4437eec`: SHA-256 `66c6a34904a232032ee5aec89961ef8e948238fe6869fe7aac12cd533ac1045a`
  - `lean/KPZDirectedLandscape/Defs/Fredholm.lean` at `4437eec`: SHA-256 `e25ba10528b60422803d08350b32fa92280460b71f063177760d7dff223c4f78`
  - `lean/KPZDirectedLandscape/Defs/DirectedLaw.lean` at `4437eec`: SHA-256 `a55ff66d4717ef0004fcfed7371dfa3649f07321ed39a5e297ed4b225ccfc69d`
- These files were approved in FPP-fluctuations and moved here by a mechanical rename (`FPPFluctuations.Landscape` →
  `KPZDirectedLandscape`, module prefix `FPPFluctuations.Landscape.Draft.Defs.` → `KPZDirectedLandscape.Defs.`), checked by
  reversing the rename byte for byte. No other change.
- Frozen: the 44 definitions, one per module under `lean/KPZDirectedLandscape/Frozen/Defs/`, each with one entry in
  `lean/frozen-anchors.json`. The four supporting theorems of these files are not frozen; they are kept in
  `KPZDirectedLandscape.Defs.FredholmLemmas` and `KPZDirectedLandscape.Defs.DirectedLawLemmas`.
- The full approval record, with the author's other rulings on the landscape formalization, is kept with the
  FPP-fluctuations campaign; this entry is a deliberate summary of it.
