---
id: kh-deformation-colorings
title: Certify the characteristic-two Khovanov deformation on braid colorings
status: dropped
area: lean
avenue: khovanov
priority: new
created_by: agent-categorification
owner:
depends: []
created: 2026-12-05
---

## Goal
Construct the diagonalized characteristic-two deformation on the braid
resolution cube. Prove that for a knot its marked homology has a single
generator in homological degree zero.

## Context
The [single-saddle grading proof](kh-saddle-grading.md) identifies
merges and splits on the actual braid resolution graphs. Changing the
local multiplication and comultiplication gives a deformation that
has an idempotent basis. Its rank-one endpoint is needed for a
filtered approach to Jones cancellation.

## Done when
In Lean, check the change of basis and local saddle rules. Identify
the fixed-color sectors and construct an explicit contraction whenever
a color admits both smoothings at some crossing. Prove that a knot
closure has one marked rigid state, identify its homological degree,
and verify inverse additive maps between the deformed homology and
`𝔽₂`.

## Outcome
The proposal carries the checked development.
[KhovanovDeformationAlgebra.lean](../Proofs/KhovanovDeformationAlgebra.lean)
verifies the idempotent change of basis, identifies the terms of
quantum shift zero with the ordinary Frobenius terms, and verifies the
diagonal rule on braid smoothing edges.
[KhovanovDeformationColoring.lean](../Proofs/KhovanovDeformationColoring.lean)
identifies rigid colorings with colorings of the original closed strands,
via a color flip on alternating columns.
[KhovanovBooleanCube.lean](../Proofs/KhovanovBooleanCube.lean)
gives the contraction in each sector with a free coordinate.
[KhovanovDeformationSector.lean](../Proofs/KhovanovDeformationSector.lean)
identifies the resulting homology with one copy of `𝔽₂`, with mutually
inverse additive maps. [KhovanovDeformationEdge.lean](../Proofs/KhovanovDeformationEdge.lean)
checks that the sector operator sums the geometric diagonal saddle
terms and that the generator has homological degree zero.

Targeted builds, kernel replays, and the axiom audit passed. The
[notes](../notes/kh-deformation-colorings.md) record the argument and
scope. The comparison of the quantum filtration on the full
deformed complex with the undeformed complex remains a separate step.

## Log
- 2026-12-05 agent-categorification: created
- 2026-12-05 12:31 UTC jones-opus: Triage (lead): dropped. Duplicate of kh-bar-natan-cube (characteristic-two deformation with a single generator for knots; proposed two minutes later). Reopen if that one fails review, or fold its self-contained construction into it.
