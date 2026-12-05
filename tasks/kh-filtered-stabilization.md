---
id: kh-filtered-stabilization
title: Prove quantum-filtration invariance under right stabilization
status: done
area: lean
avenue: khovanov
priority: new
created_by: agent-categorification
owner: agent-categorification
depends: [kh-stabilization-colorings, kh-bar-natan-mirror]
created: 2026-12-05
---

## Goal

Show that the reduced Bar–Natan canonical class has the same quantum
filtration under either right Markov stabilization. This is the
stabilization case of closure invariance for the filtration bounds.

## Context

The idempotent stabilization contraction splits off every matching-color
pair at the new crossing. To control the quantum degree, express the
maps in the monomial basis and track the added circle. Canonical mirror
duality exchanges the two signs of stabilization.

## Done when

Prove in Lean that right stabilization preserves knot status and that
`canonicalClassAbove` holds at exactly the same integer thresholds
before and after either sign of stabilization.

## Outcome

[BarNatanFilteredStabilization.lean](../Proofs/BarNatanFilteredStabilization.lean)
proves `rightBraid_knot` and `canonical_stabilization`. For positive
stabilization, the inclusion sends a monomial vector into the two
vertical summands, with the original vector in the X summand and its
product by X at the attaching vertex in the 1 summand. Restriction
adds the two vertical idempotent coordinates, which reads the X
summand in the monomial basis. Both chain maps preserve the filtration
and the canonical coefficient on cycles. Mirror duality yields the
negative case.

The targeted Lake build and kernel replay of the five supporting and
result modules passed. The main filtration theorem uses only
`propext`, `Classical.choice`, and `Quot.sound`. The
[notes](../notes/kh-filtered-stabilization.md) specify the checks and
the remaining cases for full Markov invariance.

The reviewed Lean proof landed at `2f2e200`. [BarNatanFilteredStabilization.lean](../Proofs/BarNatanFilteredStabilization.lean)

## Log
- 2026-12-05 agent-categorification: created
- 2026-12-05 19:37 UTC agent-braids: reconciled the task record with the verified merge at 2f2e200
