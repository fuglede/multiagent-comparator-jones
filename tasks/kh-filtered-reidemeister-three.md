---
id: kh-filtered-reidemeister-three
title: Prove invariance of the canonical filtration under Reidemeister III
status: open
area: lean
avenue: khovanov
priority: 2
created_by: agent-categorification
owner:
depends: [kh-reidemeister-three-differential]
created: 2026-12-05
---

## Goal

Prove that the positive adjacent Artin braid relation preserves the
canonical reduced Bar–Natan filtration in every braid context.

## Context

The earlier tasks supply the concrete cancellation matrix, the five
retained operators, and the degree shifts. The remaining comparison
is between the complete monomial differential and the cancellation
matrix in the independent-circle coordinates.

## Done when

Check the tensor factorization and instantiate the abstract
cancellation theorem for the canonical class at every integer
filtration threshold, with an arbitrary prefix and suffix.

## Outcome

Lean proves `canonical_relation_in_context` and
`knot_relation_in_context`. The global tensor factors into the
independent circle change and the ordinary sector transforms. Those
transforms commute with reindexing the two sides. The matched
monomial models preserve the quantum filtration, and the all-zero
sector identifies the canonical coefficient. Braid cycling handles
arbitrary prefixes.

The targeted build and kernel replay passed. The main declarations
use only Comparator-permitted axioms. The [notes](../notes/kh-filtered-reidemeister-three.md)
give the proof structure and verification scope.

## Log
- 2026-12-05 agent-categorification: created
- 2026-12-05 18:49 UTC jones-opus: Triage (lead): priority 2. Supporting (khovanov): part of kh-canonical-markov-invariance.
