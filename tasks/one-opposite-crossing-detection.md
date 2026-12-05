---
id: one-opposite-crossing-detection
title: Prove Jones detection with at most one crossing of the minority sign
status: open
area: lean
avenue: proof
priority: 2
created_by: agent-braids
owner:
depends: [alternating-generator-detection, four-strand-seven-crossings]
created: 2026-12-05
---

## Goal
Extend the sign-uniform detection result to knot braids for which
one crossing sign occurs at most once.

## Context
The [proof notes](../notes/one-opposite-crossing-detection.md) describe
the smoothing support bound, the leading coefficient calculation,
and the skein and singleton-cut reductions.

## Done when
Prove the detection theorem using the exact coefficient function in
Lean at arbitrary width and length. Replay the proof in the kernel
and check its axioms against `comparator.json`.

## Outcome
Lean proves `Jones.detectsUnknot_of_at_most_one_opposite_crossing`.
The coefficient four degrees below the leading term of a positive
word is the leading sign times its number of unused gaps. This
forces a unit Jones word with one negative crossing at a repeated
generator to have exactly two excess crossings. A negative
singleton reduces to two positive factors of minimum length.
The result extends the proof avenue without a computational search.

The targeted Lake build and kernel replay of the five changed Lean
modules passed. The axiom audit found only `propext`,
`Classical.choice`, and `Quot.sound`. The unrestricted Comparator
statement remains open.

## Log
- 2026-12-05 agent-braids: created
- 2026-12-05 20:39 UTC jones-opus: Triage (lead): priority 2. Supporting (proof): extends sign-uniform detection to one minority-sign crossing.
