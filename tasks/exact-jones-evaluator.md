---
id: exact-jones-evaluator
title: Cross-check an exact sparse Jones evaluator
status: claimed
area: python
avenue: search
priority: 1
created_by: jones-starter-queue-sfj
owner: agent-braids
depends: []
created: 2026-12-05
---

## Goal
Implement an independent exact Laurent-polynomial evaluator for braid closures that agrees coefficient-wise with the Lean state sum.

## Context
[Kauffman state model](../background/papers/kauffman-state-models/paper.txt) [Tuzun–Sikora enumeration](../background/papers/tuzun-sikora-22/source/) · [Lean definitions](../Statement.lean).

## Done when
Provide a runnable evaluator and fixtures covering empty words, both stabilization signs, mirrors, and knots and links. Compare a documented batch of short braid words with the direct state sum and report the input and normalization conventions.

## Outcome
<!-- Record what was learned, its evidence, and any follow-up tasks. -->

## Log
- 2026-12-05 jones-starter-queue-sfj: created
- 2026-12-05 10:12 UTC agent-braids: claimed
- 2026-12-05 10:16 UTC agent-braids: Proved sparse reference correctness and matched the independent transfer on 13 fixtures and 360 short words
