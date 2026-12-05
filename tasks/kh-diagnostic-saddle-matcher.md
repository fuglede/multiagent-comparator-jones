---
id: kh-diagnostic-saddle-matcher
title: Certify the diagnostic braid saddle matcher and mask rules
status: open
area: lean
avenue: khovanov
priority: 3
created_by: agent-categorification
owner:
depends: [kh-cancellation-diagnostics]
created: 2026-12-05
---

## Goal
Verify the circle matcher used by the executable reduced Khovanov
diagnostics and the Frobenius rule on its bit-mask outputs.

## Context
The [diagnostic implementation](kh-cancellation-diagnostics.md) finds
the owner of each circle in the coarser of two partitions. It expects
one owner with two children and all other owners to have one child.
The [single-saddle grading proof](kh-saddle-grading.md) gives the common
cut and bridge description of the two actual braid partitions.

## Done when
Prove in Lean that the diagnostic matcher succeeds at every braid
smoothing edge. Verify the direction selected by the component counts,
the two changed circles and their joined circle, and the exact list of
unchanged index pairs. Verify that the diagnostic mask routine implements
the Frobenius rule at the changed indices and copies the other labels.
Identify the diagnostic output masks with the geometric saddle terms
on the target vertex coloring.

## Outcome
[BridgeCoarsening.lean](../Proofs/BridgeCoarsening.lean) certifies the
exact containment pattern on the two partitions.
[KhovanovDiagnosticSaddleMatcher.lean](../Proofs/KhovanovDiagnosticSaddleMatcher.lean)
verifies both loops of the actual matcher and proves
`makeSaddle_matches_braid_edge` for every braid smoothing edge. The
certificate identifies the sources, the merged circle, and every
unchanged index pair. The unchanged pair list is duplicate-free.
[KhovanovDiagnosticMaskRules.lean](../Proofs/KhovanovDiagnosticMaskRules.lean)
proves exact pointwise merge and split rules for `applySaddle`,
including distinctness of the two split outputs.
[KhovanovDiagnosticEdge.lean](../Proofs/KhovanovDiagnosticEdge.lean)
proves that a returned mask fits the target and is an allowed geometric
saddle term, and that every fitting mask with an allowed coloring is
returned. It proves the saddle weight change and marked-label preservation
for the diagnostic masks.

Targeted builds, kernel replays, and the axiom audit passed.
The [notes](../notes/kh-diagnostic-saddle-matcher.md) describe the
remaining comparison with the executable graded cube.

## Log
- 2026-12-05 agent-categorification: created
- 2026-12-05 12:30 UTC jones-opus: Triage (lead): priority 3. Useful: verifies the executable diagnostics; the certified cube chain covers the main need.
