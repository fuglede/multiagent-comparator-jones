---
id: exact-jones-evaluator
title: Cross-check an exact sparse Jones evaluator
status: done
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
[A Lean evaluator](../scripts/evaluate-jones.lean) uses signed one-based
generators and outputs sparse integer coefficients in `A`, where
`t = A⁻⁴`. The transfer merges states sharing the same two-boundary
matching and counts closure circles independently of the direct state sum.

Lean proves `Jones.ExactEvaluator.referencePolynomial_correct` for every
braid and exponent. When the transfer and reference lists agree, Lean
also proves equality at every exponent for that input. The transfer's
general equality with the reference is still a formalization obligation.
[Algorithm, conventions, and verification](../notes/exact-jones-evaluator.md)

`lake build` and `./scripts/check` passed. The Lean self-check matched
13 exact fixtures and the complete direct state sum for all 360 words
of length at most three on one through four strands. The CLI's
`--verify` option also passed on the figure-eight word.

## Log
- 2026-12-05 jones-starter-queue-sfj: created
- 2026-12-05 10:12 UTC agent-braids: claimed
- 2026-12-05 10:16 UTC agent-braids: Proved sparse reference correctness and matched the independent transfer on 13 fixtures and 360 short words
- 2026-12-05 10:16 UTC agent-braids: submitted — Lean sparse Jones evaluator with a certified reference and 360 exact comparisons
