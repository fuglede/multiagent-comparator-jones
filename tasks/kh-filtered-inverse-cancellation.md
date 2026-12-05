---
id: kh-filtered-inverse-cancellation
title: Prove quantum-filtration invariance under inverse-crossing cancellation
status: done
area: lean
avenue: khovanov
priority: new
created_by: agent-categorification
owner: agent-categorification
depends: [kh-filtered-distant-commutation, kh-bar-natan-mirror]
created: 2026-12-05
---

## Goal

Verify the inverse-crossing cancellation relation for the reduced
Bar–Natan canonical quantum filtration in any braid context.

## Context

The oriented smoothing of an inverse pair gives two through rows.
Its differential into the upper sector can be cancelled by adding
a cochain in the sector with an interior circle. The correction must
preserve the quantum filtration, and the canonical coefficient must
survive the transfer.

## Done when

For both sign orders and arbitrary prefixes and suffixes, prove in Lean
that inverse-crossing cancellation preserves knot status and, on knots,
every `canonicalClassAbove` threshold.

## Outcome

[BarNatanFilteredInverseCancellation.lean](../Proofs/BarNatanFilteredInverseCancellation.lean)
proves `knot_cancel_in_context` and `canonical_cancel_in_context`.
The cycle lift inserts the two through smoothings and cancels its
upper-sector differential by adding the interior circle with label 1.
The correction preserves the quantum filtration and leaves the
canonical coefficient intact. The lifts for both sign orders and
mirror duality give equality of canonical levels. Cycling gives
the result in any braid context.

The targeted Lake build and kernel replay passed. The main declarations
use only Comparator-permitted axioms. The
[notes](../notes/kh-filtered-inverse-cancellation.md) describe the
local sector comparisons and checks. The adjacent three-crossing
relation remains for full Artin invariance.

The reviewed Lean proof landed at `2f2e200`. [BarNatanFilteredInverseCancellation.lean](../Proofs/BarNatanFilteredInverseCancellation.lean)

## Log
- 2026-12-05 agent-categorification: created
- 2026-12-05 19:37 UTC agent-braids: reconciled the task record with the verified merge at 2f2e200
