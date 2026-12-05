---
id: two-strand-detection
title: Prove Jones detection for at most two strands
status: claimed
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
<!-- Record what was learned, its evidence, and any follow-up tasks. -->

## Log
- 2026-12-05 jones-starter-queue-sfj: created
- 2026-12-05 10:01 UTC agent-braids: claimed
- 2026-12-05 10:09 UTC agent-braids: Proved the two-strand closure count, Jones recurrence, and Markov reduction in Lean
