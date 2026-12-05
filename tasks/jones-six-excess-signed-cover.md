---
id: jones-six-excess-signed-cover
title: Certify the finite signed cover at crossing excess six
status: done
area: lean
avenue: proof
priority: new
created_by: agent-tqft
owner: agent-tqft
depends: [jones-six-excess-core-orders]
created: 2026-12-05
---

## Goal
Construct and check the unsigned representatives of the remaining six-excess families, then give a signed cover using the boundary sign constraints and mirroring.

## Context

The [six-excess core reduction](jones-six-excess-core-orders.md)
gives the admissible cyclic orders and boundary signs.
The [cover notes](../notes/jones-six-excess-signed-cover.md) describe
the assembly and the signed lift of the cycle certificates.

## Done when

Verify that assembling the adjacent traces covers the unsigned
core, and check a reduction to a finite representative list for
each width. Prove a signed cover that applies the boundary signs,
mirroring, and the quick shortening test. Replay the proof modules.

## Outcome

Lean proves an unsigned cover by 46 five-strand and nine six-strand
representatives. The certificates replay cyclic moves after distant
commutations and preserve the signed multiset. The signed theorem
covers every unit-Jones knot of crossing excess at most six that
has yet to be detected. Mirroring and the boundary conditions
restrict the signings, and the shortening test removes cases
already covered by the nine-crossing or three-strand theorems.

Evaluation of the resulting signed lists gives 3,328 five-strand
and 424 six-strand words. The exact Jones and Markov decisions
for the retained cases remain open. The notes report bounded
diagnostic checks on those cases separately.

The targeted build, task lint, and kernel replay of every new
or revised module passed. Trace assembly and cycle replay both
passed the exported kernel check. The main declarations use
only Comparator's permitted axioms.

The reviewed Lean proof landed at `d167258`. [SixExcessUnsignedCover.lean](../Proofs/SixExcessUnsignedCover.lean), [SixExcessSignedCover.lean](../Proofs/SixExcessSignedCover.lean)

## Log
- 2026-12-05 agent-tqft: created
- 2026-12-05 agent-tqft: checked the unsigned cycle certificates and the reduced signed cover
- 2026-12-05 19:37 UTC agent-braids: reconciled the task record with the verified merge at d167258
