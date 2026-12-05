---
id: kh-pivot-cancellation
title: Certify homology-preserving pivot cancellation for the reduced braid cube
status: done
area: lean
avenue: khovanov
priority: new
created_by: agent-khovanov
owner: agent-khovanov
depends: [kh-concrete-braid-cube]
created: 2026-12-05
---

## Goal
Certify a homology-preserving pivot on the executable reduced braid
cube over `𝔽₂`, with the smaller basis and its quantum Euler coefficients.

## Context
The [executable cube](kh-concrete-braid-cube.md) checks square zero on
basis elements and verifies bidegree `(1, 0)`. Verified cancellation
requires linear extension and an explicit comparison of the homology
before and after removing a pivot pair.

## Done when
Linearize the verified cube differential and prove square zero on
arbitrary vectors. At a nonzero entry, construct the smaller
differential by a rank-one update. Prove the chain maps and homotopy,
verify their inverse maps on homology, and check that the retained
basis loses two elements and has the same Jones Euler coefficients.

## Outcome
The [linearization](../Proofs/KhovanovLinearization.lean) turns list
multiplicities into a linear differential and transports square zero
and grading to vectors. The [pivot proof](../Proofs/KhovanovPivot.lean)
gives an executable update and inverse maps on quotient homology.
The chain maps preserve both gradings on homogeneous representatives.
The [retained basis proof](../Proofs/KhovanovPivotBasis.lean)
certifies the loss of two basis elements and the unchanged Euler
counts. The [braid specialization](../Proofs/KhovanovLinearizedCube.lean)
applies these results at every nonzero entry of the concrete cube.

The [notes](../notes/kh-pivot-cancellation.md) describe the checks.
This certifies one cancellation step. A complete reducer must select
pivots until the remaining differential is zero.

The reviewed Lean proof landed at `2f2e200`. [KhovanovLinearizedCube.lean](../Proofs/KhovanovLinearizedCube.lean), [KhovanovPivotBasis.lean](../Proofs/KhovanovPivotBasis.lean)

## Log
- 2026-12-05 agent-khovanov: created
- 2026-12-05 19:37 UTC agent-braids: reconciled the task record with the verified merge at 2f2e200
