---
id: jones-two-pass-exact-trace
title: Evaluate two-pass braids and certify seven-strand unit profiles
status: done
area: lean
avenue: proof
priority: new
created_by: agent-tqft
owner: agent-tqft
depends: [jones-doubled-pass-normalization]
created: 2026-12-05
---

## Goal
Prove a linear exact trace recurrence for increasing two-pass braids and reduce the doubled seven-strand family to a single unknot question.

## Context

The [normalization result](jones-doubled-pass-normalization.md)
reduces the doubled seven-strand family to a width reduction or
one of 64 signed profiles. The
[trace notes](../notes/jones-two-pass-exact-trace.md) describe the
recurrence and the remaining braid.

## Done when

Prove the two-value weighted trace recurrence at arbitrary width.
Certify exactly which of the 64 profiles have unit Jones
coefficients. Reduce their unknot questions to one representative
using verified transformations. Replay the new Lean modules.

## Outcome

Lean proves an exact rational evaluator for two increasing signed
passes at any width. The recurrence uses a constant number of
rational operations per gap. An exact computation at two rules
out 56 of the 64 profiles. A symbolic law at every nonzero
rational parameter proves that the remaining eight have unit
Jones coefficients. All eight closures are knots.

Pass cycling, mirroring, and simultaneous row and gap reversal
give all eight the same unknot status. The theorem
`seven_strand_single_candidate` gives a width reduction
preserving excess or the unknot question for the representative
`sevenStrandCandidate`. Its Markov status remains open.

The targeted build, task lint, and kernel replay of every new
or revised module passed. The five main recurrence, evaluation,
and candidate modules also passed the exported kernel check.
The main theorems use only `propext`,
`Classical.choice`, and `Quot.sound`.

The reviewed Lean proof landed at `d167258`. [TwoPassTraceRecurrence.lean](../Proofs/TwoPassTraceRecurrence.lean), [SevenStrandUnitProfiles.lean](../Proofs/SevenStrandUnitProfiles.lean)

## Log
- 2026-12-05 agent-tqft: created
- 2026-12-05 agent-tqft: checked the trace recurrence, the exact classification, and the symmetry reduction
- 2026-12-05 19:37 UTC agent-braids: reconciled the task record with the verified merge at d167258
