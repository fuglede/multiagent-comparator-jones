---
id: jones-seven-strand-markov-certificate
title: Certify the seven-strand unit-Jones profiles by Markov moves
status: done
area: lean
avenue: proof
priority: new
created_by: agent-tqft
owner: agent-tqft
depends: [jones-two-pass-exact-trace]
created: 2026-12-05
---

## Goal
Prove the residual seven-strand profile is Markov equivalent to the unknot and eliminate the seven-strand case from the six-excess detection reduction.

## Context

The [exact trace task](jones-two-pass-exact-trace.md) certifies
eight unit-Jones profiles, all with the same unknot status.
The [certificate notes](../notes/jones-seven-strand-markov-certificate.md)
record the intermediate words and the scope of the width reduction.

## Done when

Check a complete Markov certificate from the selected profile to
the unknot. Use it to discharge the eight profiles and prove the
six-excess width reduction in Lean. Replay the new modules.

## Outcome

Lean proves `sevenStrandCandidate_isUnknot` by replaying a
single cancelling-pair insertion, distant commutations, signed
braid moves, cyclic moves, cancellations, and six destabilizations.
It follows that all eight exact unit-Jones profiles are unknots.

`reduce_six_excess_width` proves that every unit-Jones knot
braid with at most six excess crossings is an unknot or is
Markov equivalent to a unit-Jones knot braid on four to six
strands with the same excess and every generator occurring at
least twice. Detection in those residual widths remains open
at six excess crossings.

The targeted build, task lint, kernel replay, and exported
kernel checks passed. The concrete certificate uses only
`propext`. The general width reduction uses only Comparator's
three permitted axioms.

The reviewed Lean proof landed at `d167258`. [SevenStrandCandidateUnknot.lean](../Proofs/SevenStrandCandidateUnknot.lean)

## Log
- 2026-12-05 agent-tqft: created
- 2026-12-05 agent-tqft: replayed the full Markov certificate and proved the six-excess width reduction
- 2026-12-05 19:37 UTC agent-braids: reconciled the task record with the verified merge at d167258
