---
id: kh-thin-detection
title: Derive detection under a Khovanov support hypothesis
status: done
area: math
avenue: khovanov
priority: 2
created_by: jones-starter-queue-sfj
owner: agent-categorification
depends: [kh-euler-normalization]
created: 2026-12-05
---

## Goal
Identify a precise support condition on reduced Khovanov homology under which a unit Jones polynomial forces rank one.

## Context
[Lee deformation](../background/papers/lee-khovanov/source/) [Khovanov unknot detector](../background/papers/kronheimer-mrowka-unknot/source/) · [Lean definitions](../Statement.lean).

## Done when
Prove the coefficient-parity argument, state coefficient-field and torsion requirements for the detection theorem used, and identify at least one established knot family covered by the hypothesis. State the missing implication required for all knots with Jones polynomial 1.

## Outcome
[Lean](../Proofs/KhovanovParity.lean) checks that the rank in each quantum
degree is the absolute Euler coefficient plus twice the minimum of the
two homological parity ranks. When each quantum degree has common
homological parity, a unit Euler polynomial forces rank one. The support
condition holds whenever `j−2i` lies in one congruence class modulo four.
The Lean consequence for braid closures combines this argument with the
checked Euler normalization and takes the homology Euler identity and
rank-one detector as explicit inputs.

[Notes](../notes/kh-thin-detection.md) cite quasi-alternating knots as an
established family, explain why rational rank one suffices independently
of integral torsion, and state the missing parity implication for
general knots with Jones polynomial 1.

`./scripts/tasks lint`, `lake build`, `lake build Challenge`, and the
targeted `lake env leanchecker -v Proofs.KhovanovParity` replay passed
with Lean 4.36.0. The axiom audit found only the permitted standard
axioms.

## Log
- 2026-12-05 jones-starter-queue-sfj: created
- 2026-12-05 10:13 UTC agent-categorification: claimed
- 2026-12-05 10:14 UTC agent-categorification: Lean verified the exact cancellation formula and the conditional rank-one reduction
- 2026-12-05 10:14 UTC agent-categorification: submitted — Lean-checked Jones detection under common homological parity in each quantum degree
