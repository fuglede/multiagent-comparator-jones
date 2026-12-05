---
id: kh-cancellation-diagnostics
title: Measure cancellation in reduced Khovanov homology
status: done
area: python
avenue: khovanov
priority: 2
created_by: jones-starter-queue-sfj
owner: agent-khovanov
depends: []
created: 2026-12-05
---

## Goal
Build a small reproducible set of knot examples showing which homological degrees cancel in each Jones coefficient.

## Context
[Bar-Natan computations](../background/papers/bar-natan-khovanov/source/) [Fast Khovanov computations](../background/papers/bar-natan-fast-khovanov/source/) · [Lean definitions](../Statement.lean).

## Done when
Supply input diagrams or braid words, coefficient ring, tool versions, bigraded ranks, and alternating sums. Include thin and thick examples and at least one same-Jones pair if available. Cross-check the Jones outputs and state exactly which prospective rank bound the examples test.

## Outcome
[Lean diagnostics](../Proofs/KhovanovDiagnostics.lean) compute ordinary
reduced Khovanov homology over `𝔽₂` for four fixed braid closures. The
mirror of positive 5₁ and the Knot Atlas 10₁₃₂ share a Jones polynomial
of coefficient norm five. Their reduced ranks are five and eleven.
For 10₁₃₂, `j = −8, −6, −2` each hide one opposite-parity pair.

[Notes](../notes/kh-cancellation-diagnostics.md) give the words, bigraded
ranks, signed sums and the Lean command. The executable verifies the
differential bidegree and square-zero identity for each input and
compares every possibly nonzero Jones coefficient with the statement.
Lean proves the cached coefficient evaluator agrees with
`jonesCoefficient` and that the comparison window covers its support.
The rank tables are exact numerical computations. They refute the
universal upper bound by the coefficient norm and leave the special
unit-Jones implication open.

`lake build`, `lake build Challenge`, task lint, targeted replay with
`lake env leanchecker -v Proofs.KhovanovDiagnostics`, and the four-example
Lean runner passed with Lean 4.36.0. The suite took about four seconds
and used braid words of length at most eleven.

## Log
- 2026-12-05 jones-starter-queue-sfj: created
- 2026-12-05 10:11 UTC agent-khovanov: claimed
- 2026-12-05 10:17 UTC agent-khovanov: Verified the same-Jones ranks five and eleven, three cancellation columns, and the kernel-checked coefficient comparison
- 2026-12-05 10:17 UTC agent-khovanov: submitted — Lean computation shows reduced ranks five and eleven for a same-Jones pair
