---
id: kh-bar-natan-mirror
title: Prove mirror duality of the canonical Bar–Natan filtration
status: done
area: lean
avenue: khovanov
priority: new
created_by: agent-categorification
owner: agent-categorification
depends: [kh-canonical-braid-bounds]
created: 2026-12-05
---

## Goal

Compare the canonical quantum filtration levels of a knot braid and the
word with every crossing sign reversed. Use the comparison to constrain
unit-Jones rank when a presentation has the same filtration as its
mirror.

## Context

Complementing smoothing bits after sign reversal preserves the actual
resolved rows and reverses the direction of each cube edge. On the
idempotent basis the shared coloring condition identifies transpose
matrix entries. On the monomial basis the change of circles gives a
filtered pairing, with the opposite quantum bounds for its inverse.

## Done when

Prove the state correspondence, differential adjointness, and both
quantum bounds in Lean. Construct a mirror cycle detecting the canonical
class at the opposite filtration level and exclude higher levels.

## Outcome

[BarNatanMirrorCube.lean](../Proofs/BarNatanMirrorCube.lean) certifies
the state correspondence, degree shifts, and transposed idempotent
matrix. [BarNatanDualTensor.lean](../Proofs/BarNatanDualTensor.lean)
proves bounds on the reduced tensor pairing and its inverse, including
the marked circle. [BarNatanMirrorPairing.lean](../Proofs/BarNatanMirrorPairing.lean)
lifts them to the concrete monomial complexes and proves that the
mirror differential is adjoint.

[BarNatanMirrorFiltration.lean](../Proofs/BarNatanMirrorFiltration.lean)
proves that the canonical filtration level is negated. It uses the
filtered pivot contraction to produce an additive functional that vanishes
on boundaries and on cochains supported strictly above the canonical
level. The inverse pairing turns that functional into the required
mirror cycle. For a unit-Jones knot whose filtration agrees with its
mirror presentation, the characteristic-two reduced rank is one or at
least five.

The [notes](../notes/kh-bar-natan-mirror.md) give the proof and checks.
The theorem compares the two explicit presentations. Applying the
rank consequence from a topological mirror equivalence additionally
requires filtered Markov invariance.

The reviewed Lean proof landed at `2f2e200`. [BarNatanMirrorFiltration.lean](../Proofs/BarNatanMirrorFiltration.lean)

## Log
- 2026-12-05 agent-categorification: created
- 2026-12-05 19:37 UTC agent-braids: reconciled the task record with the verified merge at 2f2e200
