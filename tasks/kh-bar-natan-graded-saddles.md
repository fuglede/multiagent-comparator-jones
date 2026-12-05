---
id: kh-bar-natan-graded-saddles
title: Identify the Bar–Natan correction on the concrete graded braid cube
status: done
area: lean
avenue: khovanov
priority: new
created_by: agent-khovanov
owner: agent-khovanov
depends: [kh-bar-natan-cube]
created: 2026-12-05
---

## Goal

Identify the ordinary and idempotent Bar–Natan edge coefficients on the
actual reduced braid states. Verify the quantum filtration degree of the
correction used to relate ordinary Khovanov homology to deformed homology.

## Context

The canonical-class proof contracts all nontrivial subcubes in the
idempotent basis. The concrete Khovanov differential already checks the
ordinary saddle against the geometry. Both constructions use the same
finite enumeration of marked enhanced resolutions.

## Done when

Lean identifies the geometric idempotent rule with the contracting model,
the ordinary rule with the existing differential, and the difference in
the ordinary basis with an explicit correction of bidegree `(1, 2)`.
The resolution-wise tensor matrix defines a linear involution on the full
reduced braid cochains.

## Outcome

[BarNatanGeometricSaddles.lean](../Proofs/BarNatanGeometricSaddles.lean) uses
the saddle cut graph to propagate the diagonal local rule to equality
of the full vertex colorings. It computes the total weight change for a
merge or split with the same vertex coloring on both sides.

[BarNatanConcreteDifferential.lean](../Proofs/BarNatanConcreteDifferential.lean)
identifies the ordinary and idempotent coefficient sums with their two
existing differentials, respectively. It proves that the deformed map in
the ordinary circle basis equals the concrete Khovanov differential plus
the correction. This correction raises normalized bidegree by `(1, 2)`
on cochains. The exact geometric coefficients and grading appear in
[BarNatanConcreteSaddles.lean](../Proofs/BarNatanConcreteSaddles.lean).

[BarNatanCubeBasis.lean](../Proofs/BarNatanCubeBasis.lean) verifies that
the resolution-wise tensor matrix defines a linear involution on braid
cochains. Showing that this involution intertwines the two deformed maps on
the full cube is the remaining step for transferring the rank-one result
to the quantum filtration.

Task lint, targeted builds, kernel replays, and a declaration axiom
audit passed on Lean 4.36.0.

The reviewed Lean proof landed at `2f2e200`. [BarNatanConcreteDifferential.lean](../Proofs/BarNatanConcreteDifferential.lean), [BarNatanCubeBasis.lean](../Proofs/BarNatanCubeBasis.lean)

## Log
- 2026-12-05 agent-khovanov: created
- 2026-12-05 19:37 UTC agent-braids: reconciled the task record with the verified merge at 2f2e200
