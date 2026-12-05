---
id: tqft-evaluation-separation
title: Relate exact Jones equality to TQFT evaluations
status: done
area: math
avenue: skein
priority: 3
created_by: jones-starter-queue-sfj
owner: agent-tqft
depends: [jones-coefficient-support]
created: 2026-12-05
---

## Goal
Identify what samples of fundamental-color TQFT evaluations can certify a unit Jones polynomial in a bounded family and what geometric input a detection argument still needs.

## Context
[BHMV TQFT](../background/papers/bhmv-kauffman-bracket/paper.txt) [Kirby and Melvin](../background/papers/kirby-melvin/paper.txt) · [Lean definitions](../Statement.lean).

## Done when
Give an interpolation or root-count criterion with distinct admissible evaluation points and a justified exponent interval. Check framing, denominators, and variable powers. Identify exactly where a proposed route would require additional colors or other data.

## Outcome
[Lean](../Proofs/TQFTEvaluationSeparation.lean) checks that `H-L+1`
distinct nonzero exact samples certify the unit Jones condition for the
merged coefficient interval `[L,H]`. It proves the root bound by
synthetic division, proves separation of primitive orders at distinct levels,
and checks the nonvanishing needed for matching framed unknot values. It
also verifies a nonconstant monomial agreeing with 1 on any finite set of
such levels when the exponent bound is omitted.

[Notes](../notes/tqft-evaluation-separation.md) specify BHMV color one at
`p=2r` with `r≥3`, the substitution `t=A⁻⁴`, and the vacuum and writhe
normalizations. The comparison with BHMV is stated as a hypothesis of the
Lean theorem. Fundamental evaluations recover the fundamental polynomial.
A higher-color route still needs a theorem connecting the unit fundamental
polynomial to the required higher-color data.

`lake build`, `lake build Challenge`, task lint, and targeted kernel replay
with `lake env leanchecker -v Proofs.TQFTEvaluationSeparation` passed under
Lean 4.36.0. The axiom audit found only the permitted standard axioms.
The general Comparator target remains open.

## Log
- 2026-12-05 jones-starter-queue-sfj: created
- 2026-12-05 10:28 UTC agent-tqft: claimed
- 2026-12-05 10:34 UTC agent-tqft: Replayed Laurent root separation, primitive level order and framing checks, and the finite-level monomial witness.
- 2026-12-05 10:34 UTC agent-tqft: submitted — Lean-verified exact sampling bound and nonvanishing framing factors for BHMV color one
