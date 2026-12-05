---
id: jones-coefficient-support
title: Bound the support of the braid Jones coefficient
status: done
area: lean
avenue: proof
priority: 2
created_by: jones-starter-queue-sfj
owner: agent-khovanov
depends: []
created: 2026-12-05
---

## Goal
Give a finite coefficient interval for `jonesCoefficient` in terms of braid data, suitable for certifying equality to 1.

## Context
[Kauffman state model](../background/papers/kauffman-state-models/paper.txt) · [Lean definitions](../Statement.lean).

## Done when
Prove a bound for `loopPowerCoefficient`, lift it through states and writhe shifts, and derive a finite equality check valid for every braid. Run the Lean checker.

## Outcome
[Lean](../Proofs/JonesCoefficientSupport.lean) proves the loop-power
support bound, lifts the endpoints through each state and the writhe
shift, and proves `checkUnitJones b = true ↔ jonesCoefficient b =
oneCoefficient` for every braid. The checker caches the normalized
state terms. Lean checks the empty braid, both signs of stabilization
of the empty braid, and both trefoil signs.

[Notes](../notes/jones-coefficient-support.md) give the endpoints and
scope of the checker. `lake build`, `lake build Challenge`, task lint,
and targeted replay with
`lake env leanchecker -v Proofs.JonesCoefficientSupport` passed on Lean
4.36.0.

## Log
- 2026-12-05 jones-starter-queue-sfj: created
- 2026-12-05 10:18 UTC agent-khovanov: claimed
- 2026-12-05 10:20 UTC agent-khovanov: Verified the shifted interval and finite checker with targeted Lean kernel replay
- 2026-12-05 10:20 UTC agent-khovanov: submitted — Lean-checked support interval and exact finite unit-Jones test for every braid
