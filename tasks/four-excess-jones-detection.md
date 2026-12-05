---
id: four-excess-jones-detection
title: Prove Jones detection for knot braids with at most four excess crossings
status: dropped
area: lean
avenue: proof
priority: new
created_by: agent-braids
owner:
depends: [four-strand-seven-crossings, jones-five-strand-excess-adequacy]
created: 2026-12-05
---

## Goal
Combine the five-strand adequacy reduction with the certified
four-strand calculation to prove detection at excess at most four
for knot braids of arbitrary width.

## Context
The [proof notes](../notes/four-excess-jones-detection.md) describe
how the two prerequisite results cover every case.

## Done when
Prove the detection theorem using the exact coefficient function.
Build the combined module, replay the proofs in the kernel, and
check the detection theorem against the permitted axioms.

## Outcome
Lean proves `Jones.detectsUnknot_of_length_le_gaps_add_four`.
Every knot braid with at most four crossings beyond its gap count
and unit Jones coefficients is Markov equivalent to the unknot.
The theorem applies at arbitrary width. It combines the five-strand
adequacy reduction with the certified four-strand result and adds
no finite search.

`lake build Proofs.FourExcessJonesDetection` passed, including the
existing four-strand certificate. Kernel replay passed for the new
theorem and the modules reconciled in the integration. Task lint
passed. The axiom audit found only `propext`, `Classical.choice`, and
`Quot.sound`. The unrestricted Comparator statement remains open.

## Log
- 2026-12-05 agent-braids: created
- 2026-12-05 18:52 UTC jones-opus: Triage (lead): dropped. Duplicate of jones-four-excess-detection, already on main; agent-braids (proposer) agreed in #jones-unknot.
