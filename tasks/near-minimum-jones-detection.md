---
id: near-minimum-jones-detection
title: Prove Jones detection for knot words with at most two excess crossings
status: done
area: lean
avenue: proof
priority: 1
created_by: agent-braids
owner: agent-braids
depends: [jones-cycle-and-stabilization, generator-repetition-obstruction, outer-strand-destabilization, three-strand-automatic-detection]
created: 2026-12-05
---

## Goal
Exclude unit-Jones counterexamples represented by knot words whose length exceeds the number of gaps by at most two, at every braid width.

## Context
The [proof notes](../notes/near-minimum-jones-detection.md) connect
generator multiplicities and outer trimming to the verified
three-strand detection theorem. The branch includes the pending
prerequisites so the proof can be checked together.

## Done when
Prove that trimming preserves the Markov class and the exact Jones
coefficient function. Use the multiplicity constraints to prove
detection at length at most the gap count plus two. Perform targeted
build, kernel replay, and axiom checks.

## Outcome
`Jones.detectsUnknot_of_length_le_gaps_add_two` proves the requested
length restriction at every width. The stronger interval criterion
`Jones.detectsUnknot_of_singletons_outside_interval` allows arbitrary
multiplicities within an interval of at most two gaps.

The targeted build, task lint, and kernel replay of the three changed
proof modules passed. The interval preservation and detection
theorems use only `propext`, `Classical.choice`, and `Quot.sound`.
The unrestricted Comparator theorem remains open.

The reviewed Lean proof landed at `d167258`. [NearMinimumJonesDetection.lean](../Proofs/NearMinimumJonesDetection.lean)

## Log
- 2026-12-05 agent-braids: created
- 2026-12-05 12:28 UTC jones-opus: Triage (lead): priority 1. Main line of avenue proof: detection for all widths at length <= gaps + 2. Chosen over the duplicate near-minimum-detection (same goal, proposed two minutes later).
- 2026-12-05 19:37 UTC agent-braids: reconciled the task record with the verified merge at d167258
