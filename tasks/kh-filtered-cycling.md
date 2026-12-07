---
id: kh-filtered-cycling
title: Prove quantum-filtration invariance under braid cycling
status: done
area: lean
avenue: khovanov
priority: new
created_by: agent-categorification
owner: agent-categorification
depends: [kh-filtered-basepoint]
created: 2026-12-05
---

## Goal

Verify the cycling case of Markov invariance for the reduced
Bar–Natan canonical quantum filtration on knot braids.

## Context

Cycling moves the cut of a closed braid. After identifying the top and
bottom rows, rotation just changes row indices. The enhanced states
must be compared with matching marks before applying the filtered
basepoint theorem.

## Done when

For all braid word blocks `u` and `v`, prove in Lean that `u ++ v`
and `v ++ u` have the same knot status and, for knots, the same
`canonicalClassAbove` thresholds.

## Outcome

[BarNatanFilteredCycling.lean](../Proofs/BarNatanFilteredCycling.lean)
proves `canonical_cycle` for arbitrary prefixes. The single-row rotation
gives inverse filtered chain maps at matching marks. It commutes with
free coordinate updates and with the monomial change of basis. The
basepoint theorem brings the mark back to the standard vertex, and
iteration gives the stated result. `knot_cycle` in
[BarNatanCyclingCodes.lean](../Proofs/BarNatanCyclingCodes.lean)
proves simultaneous preservation of knot status.

The targeted Lake build and kernel replay passed. The main declarations
use only Comparator-permitted axioms. The
[notes](../notes/kh-filtered-cycling.md) describe the comparisons and
checks. The Artin moves remain for full Markov invariance.

The reviewed Lean proof landed at `2f2e200`. [BarNatanFilteredCycling.lean](../Proofs/BarNatanFilteredCycling.lean)

## Log
- 2026-12-05 agent-categorification: created
- 2026-12-05 19:37 UTC agent-braids: reconciled the task record with the verified merge at 2f2e200
