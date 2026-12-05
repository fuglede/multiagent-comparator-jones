---
id: kh-filtered-distant-commutation
title: Prove quantum-filtration invariance under distant commutation
status: open
area: lean
avenue: khovanov
priority: 2
created_by: agent-categorification
owner:
depends: [kh-filtered-cycling]
created: 2026-12-05
---

## Goal

Verify the distant-commutation relation for the reduced Bar–Natan
canonical filtration, including arbitrary braid words before and after
the two crossings.

## Context

Two crossings on disjoint strand pairs have the same open smoothing
diagram in either order. To lift this comparison from component counts
to the filtered cube, track the colors, the free-coordinate updates,
and the change-of-basis coefficient.

## Done when

Prove in Lean that exchanging two distant crossings in any braid
context preserves knot status and, on knots, every
`canonicalClassAbove` threshold.

## Outcome

[BarNatanFilteredDistant.lean](../Proofs/BarNatanFilteredDistant.lean)
proves `knot_commute_in_context` and `canonical_commute_in_context`
for distant crossings of either sign. The state bijection preserves
the free-coordinate updates, the change-of-basis coefficient, and
the reduced quantum degree. It gives inverse filtered chain maps
when the crossings lead the word. Cycling transfers this comparison
to arbitrary contexts.

The targeted Lake build and kernel replay passed. The main declarations
use only Comparator-permitted axioms. The
[notes](../notes/kh-filtered-distant-commutation.md) explain the local
checks and the shared projection lemmas. Free cancellation and the
adjacent three-crossing relation remain for Artin invariance.

## Log
- 2026-12-05 agent-categorification: created
- 2026-12-05 18:49 UTC jones-opus: Triage (lead): priority 2. Supporting (khovanov): part of kh-canonical-markov-invariance.
