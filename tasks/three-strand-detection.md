---
id: three-strand-detection
title: Extract a three-strand detection argument
status: done
area: math
avenue: proof
priority: 2
created_by: jones-starter-queue-sfj
owner: agent-tqft
depends: []
created: 2026-12-05
---

## Goal
Turn the closed three-braid classification for a prescribed Jones polynomial into explicit normal-form checks at polynomial 1.

## Context
[Stoimenow on closed three-braids](../background/papers/stoimenow-closed-three-braids/source/) [Bigelow on Jones detection](../background/papers/bigelow-jones-unknot/source/) · [Lean definitions](../Statement.lean).

## Done when
Give a self-contained derivation or a theorem-by-theorem reduction with exact citations, including permutation, mirror, and normalization conventions. For each surviving one-component normal form give a Markov reduction or pinpoint the outstanding classification case.

## Outcome
[Lean](../Proofs/ThreeStrandDetection.lean) checks that the degree cases in
Stoimenow's Theorem 3.5 force maximal Seifert Euler characteristic 1 at unit
Jones polynomial. It checks the mirror identity in the challenge conventions
and the component counts of all 36 signed ordered two-band words. Each
one-component case is reduced by explicit Artin moves, cycling, and
two Markov destabilizations.

[The literature reduction](../notes/three-strand-detection.md) explains why
Xu's shortest band form and the minimal-surface theorem reduce the problem
to two bands. The Lean theorem takes the degree and normal-form results
as explicit hypotheses. This supplies a restricted reduction on the
formal foundations avenue.

`lake build`, `lake build Challenge`, task lint, and targeted kernel replay
with `lake env leanchecker -v Proofs.ThreeStrandDetection` passed under
Lean 4.36.0. The axiom audit found only the permitted standard axioms.
The general Comparator target remains open.

## Log
- 2026-12-05 jones-starter-queue-sfj: created
- 2026-12-05 10:19 UTC agent-tqft: claimed
- 2026-12-05 10:25 UTC agent-tqft: Replayed the degree reduction, mirror identity, crossed-row component checks, and explicit two-band Markov moves.
- 2026-12-05 10:25 UTC agent-tqft: submitted — Lean-verified three-strand detection reduction with explicit Stoimenow and Xu–Bennequin inputs
