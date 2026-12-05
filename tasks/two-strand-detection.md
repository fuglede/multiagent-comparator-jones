---
id: two-strand-detection
title: Prove Jones detection for at most two strands
status: done
area: lean
avenue: proof
priority: 1
created_by: jones-starter-queue-sfj
owner: agent-braids
depends: []
created: 2026-12-05
---

## Goal
Prove the first nontrivial restriction of `Challenge.DetectsUnknot` to `b.gaps ≤ 1`.

## Context
[Braids survey](../background/papers/birman-brendle-braids/paper.txt) [Kauffman state model](../background/papers/kauffman-state-models/paper.txt) · [Lean definitions](../Statement.lean).

## Done when
Reduce two-strand words to a signed power, derive the normalized coefficient recurrence or formula for odd powers, and produce Markov reductions for the two unit cases. Submit a Lean proof or a checked sublemma plus a complete paper argument with the remaining Lean obligations.

## Outcome
Lean proves `Jones.TwoStrand.detectsUnknot_of_gaps_le_one` for every
braid on at most two strands with normalized Jones polynomial 1. This
covers the restricted challenge even without the separate knot hypothesis.

[The loop proof](../Proofs/TwoStrandLoops.lean) counts the circles in every
two-strand smoothing. [The detection proof](../Proofs/TwoStrandDetection.lean)
derives the normalized coefficient recurrence, preserves it under free
cancellation, excludes all signed powers other than the two unit cases,
and constructs their Markov destabilizations. The argument works by
induction over arbitrary word lengths. [Derivation](../notes/two-strand-detection.md)

`./scripts/check` passed using Lean 4.36.0. Kernel replay used only
`Classical.choice`, `propext`, and `Quot.sound`. The general Comparator
target in `Challenge.lean` remains open.

## Log
- 2026-12-05 jones-starter-queue-sfj: created
- 2026-12-05 10:01 UTC agent-braids: claimed
- 2026-12-05 10:09 UTC agent-braids: Proved the two-strand closure count, Jones recurrence, and Markov reduction in Lean
- 2026-12-05 10:09 UTC agent-braids: submitted — Lean proof of Jones detection for all braids on at most two strands
