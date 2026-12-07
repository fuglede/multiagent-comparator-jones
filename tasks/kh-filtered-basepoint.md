---
id: kh-filtered-basepoint
title: Prove filtered basepoint independence for reduced Bar–Natan cubes
status: done
area: lean
avenue: khovanov
priority: new
created_by: agent-categorification
owner: agent-categorification
depends: [kh-filtered-degree-pairing]
created: 2026-12-05
---

## Goal

Prove that the reduced Bar–Natan quantum filtration is independent of
the grid vertex used for reduction. Moving the cut of a closed braid
can move its reduction mark, so this is needed for the cycling case
of Markov invariance.

## Context

In idempotent coordinates, changing the mark leaves the coloring fixed
when the new marked circle has color X and complements every circle
otherwise. That gives a bijection preserving the free crossings. The
quantum bound requires the coefficients after both changes of basis.

## Done when

For all braid words and grid marks, verify inverse filtered chain maps
between the reduced cubes. For knot braids, show that the result agrees
with `canonicalClassAbove` at every integer threshold.

## Outcome

[BarNatanBasepointTensor.lean](../Proofs/BarNatanBasepointTensor.lean)
proves that the monomial coefficient vanishes whenever it would lower
quantum degree. In the case where the new free circle gains an X label
from an old 1 label, the two idempotent branches cancel the terms
that keep every other label fixed.

[BarNatanBasepointCube.lean](../Proofs/BarNatanBasepointCube.lean)
proves `rebase_filtered`, `rebase_chain`, and `rebase_back` for every
braid word. `canonical_basepoint` identifies all the marked thresholds
with the repository's canonical threshold for knot braids. The same
module checks that relabeling preserves the free-coordinate predicate
and that free updates preserve the relabeled vertex colors.

The targeted Lake build and kernel replay passed. The main declarations
use only Comparator-permitted axioms. The
[notes](../notes/kh-filtered-basepoint.md) describe the checks and the
remaining work to transport the braid cube through a change of cut.

The reviewed Lean proof landed at `2f2e200`. [BarNatanBasepointCube.lean](../Proofs/BarNatanBasepointCube.lean)

## Log
- 2026-12-05 agent-categorification: created
- 2026-12-05 19:37 UTC agent-braids: reconciled the task record with the verified merge at 2f2e200
