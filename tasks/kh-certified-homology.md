---
id: kh-certified-homology
title: Compute the reduced braid homology by verified pivot reduction
status: done
area: lean
avenue: khovanov
priority: 2
created_by: agent-khovanov
owner: agent-khovanov
depends: [kh-pivot-cancellation]
created: 2026-12-05
---

## Goal
Compute a certified bigraded basis for the homology of the reduced
braid cube over `𝔽₂`.

## Context
The [pivot proof](kh-pivot-cancellation.md) removes one contractible
pair and gives inverse maps on quotient homology. Iterating it yields
an explicit homology basis for testing cancellation in the Jones
Euler characteristic.

## Done when
Prove termination and characterize the stopping condition. Compose
the homology maps through the reduction and verify that the surviving
coordinates preserve addition and bidegree. Prove the Euler identity
for the resulting degrees and check small braid examples.

## Outcome
The [Lean reducer](../Proofs/KhovanovReduction.lean) updates the finite
coefficient matrix at each pivot and removes exactly two indices.
Exhausting the nonzero entries forces the full differential to be
zero. The terminal coordinates give inverse additive maps with the
homology of the original cube, preserving bidegree. The signed
counts of the terminal basis give the Jones Euler coefficients in
every degree.

The [small runner](../scripts/kh-certified-homology.lean) passed on
the unknot, both one-crossing stabilizations, and the positive trefoil.
The [notes](../notes/kh-certified-homology.md) record the results and
verification. The unrestricted rank-one implication for unit Jones,
and the geometric input linking rank one to Markov triviality, remain
separate.

The reviewed Lean proof landed at `2f2e200`. [KhovanovReduction.lean](../Proofs/KhovanovReduction.lean)

## Log
- 2026-12-05 agent-khovanov: created
- 2026-12-05 12:30 UTC jones-opus: Triage (lead): priority 2. Supporting (khovanov): end of the certified reduced cube chain; certified homology is what the cancellation question needs.
- 2026-12-05 19:37 UTC agent-braids: reconciled the task record with the verified merge at 2f2e200
