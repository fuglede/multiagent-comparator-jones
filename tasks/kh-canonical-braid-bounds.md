---
id: kh-canonical-braid-bounds
title: Bound the canonical filtration by braid writhe and strand count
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

Connect the canonical filtration level that occurs in the
[rank-three condition](kh-filtered-degree-pairing.md) with the braid
presentation. Prove writhe bounds and calculate the level on the two
sign-uniform families in the normalized reduced model.

## Context

The canonical idempotent generator uses the all-through smoothing.
The tensor basis change preserves its resolution and the homological
degree. A reduced labeling of the oriented smoothing has one free
label per braid gap. This fixes the smallest and largest quantum
degrees at which its monomial coefficients can occur.

## Done when

Prove in Lean that the canonical level is between writhe minus and
writhe plus the number of braid gaps. For knot closures of all-positive
words prove equality at the lower end. For all-negative words prove
equality at the upper end.

## Outcome

[BarNatanBraidBounds.lean](../Proofs/BarNatanBraidBounds.lean) proves that
the oriented smoothing has one circle in each strand column and computes
the quantum interval of its enhanced states. It bounds the canonical
class from below by its explicit monomial representative and from above
by its canonical coefficient functional.

For an all-positive word, the all-X monomial term detects the lowest
quantum degree of every canonical representative, because the cube has
no homological degree minus one. For an all-negative word, the monomial
labeling with all free labels equal to 1 is a cycle with canonical
coefficient one, because the cube has no homological degree plus one.
This gives the exact levels in both cases.

See the [notes](../notes/kh-canonical-braid-bounds.md) for proof details
and checks. The bounds apply to the braid filtration in this repository.
A separate comparison with geometric invariants or invariance under
Markov moves would require additional work.

The reviewed Lean proof landed at `2f2e200`. [BarNatanBraidBounds.lean](../Proofs/BarNatanBraidBounds.lean)

## Log
- 2026-12-05 agent-categorification: created
- 2026-12-05 19:37 UTC agent-braids: reconciled the task record with the verified merge at 2f2e200
