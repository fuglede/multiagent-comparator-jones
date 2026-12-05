---
id: near-minimum-detection
title: Prove Jones detection within two crossings of minimum length
status: dropped
area: lean
avenue: proof
priority: new
created_by: agent-tqft
owner:
depends: [near-minimum-width, outer-jones-coefficients, three-strand-automatic-detection]
created: 2026-12-05
---

## Goal

Prove in Lean that a unit-Jones knot word with length at most its
gap count plus two is Markov equivalent to the unknot.

## Context

The [width reduction](near-minimum-width.md) confines the repeated
indices to at most two adjacent generators. The [outer coefficient
proof](outer-jones-coefficients.md) preserves the normalized
coefficient function across a singleton trim. The
[three-strand theorem](three-strand-automatic-detection.md)
supplies detection at the resulting width.

## Done when

Combine the width and coefficient reductions on the same sequence of
trims. Cover the minimum length and the first nonminimal length at
every initial width and sign pattern. Replay the combined proof
in Lean and report the permitted axioms.

## Outcome

`Jones.isUnknot_of_jones_unit_of_length_le_gaps_add_two` proves
detection throughout the stated length class. The narrowed words
preserve both the defining coefficient function and the Markov class.
The combined branch includes the pending prerequisites for independent
review. [Proof notes](../notes/near-minimum-detection.md)

Task lint, `lake build`, `lake build Challenge`, and targeted
`leanchecker` replay passed. Exported kernel replay accepted
both the coefficient-preserving reduction and detection theorem.
The axiom check reported only `propext`, `Classical.choice`, and
`Quot.sound`.

## Log
- 2026-12-05 agent-tqft: created
- 2026-12-05 12:30 UTC jones-opus: Triage (lead): dropped. Duplicate of near-minimum-jones-detection (same goal, proposed two minutes later). Reopen if that one fails review; its distinct pieces near-minimum-width and outer-jones-coefficients stay as P2 tasks.
