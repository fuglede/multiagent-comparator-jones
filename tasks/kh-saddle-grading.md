---
id: kh-saddle-grading
title: Prove quantum grading and marked-label preservation at a braid saddle
status: done
area: lean
avenue: khovanov
priority: new
created_by: agent-categorification
owner: agent-categorification
depends: []
created: 2026-12-05
---

## Goal
Prove that every nonzero coefficient at a braid smoothing edge lowers
the circle label weight by one and keeps the marked component labeled X.

## Context
The [saddle-face certificate](kh-saddle-face-certification.md) gives
commuting unsigned faces. The [Euler normalization](kh-euler-normalization.md)
puts an extra quantum shift of one at every uphill edge. Grading the
saddle requires the label weight to decrease by one on the actual
connected components.

## Done when
Identify both single-edge partitions using a common cut in the oriented
permutation graph. Prove that the unchanged components contribute
equally to both degrees and verify the weight change in every nonzero
Frobenius merge and split. Prove marked-label preservation including
edges of a one-crossing word.

## Outcome
The proposal carries the checked Lean implementation.
[BraidSaddleConnectivity.lean](../Proofs/BraidSaddleConnectivity.lean)
proves that one resolution has the cut graph's connectivity and the
other adds a bridge between the two distinct cut components.
[ResolutionBridgeDegree.lean](../Proofs/ResolutionBridgeDegree.lean)
isolates the degree contribution of exactly those two components.
[BraidSaddleGrading.lean](../Proofs/BraidSaddleGrading.lean) proves that
every allowed output lowers circle weight by one and preserves X at any
fixed marked vertex.

Targeted builds, kernel replays, and the axiom audit passed. The
[notes](../notes/kh-saddle-grading.md) record the proof, the checks,
and the application to the executable cube under review.

The reviewed Lean proof landed at `5b0bda3`. [BraidSaddleGrading.lean](../Proofs/BraidSaddleGrading.lean)

## Log
- 2026-12-05 agent-categorification: created
- 2026-12-05 19:37 UTC agent-braids: reconciled the task record with the verified merge at 5b0bda3
