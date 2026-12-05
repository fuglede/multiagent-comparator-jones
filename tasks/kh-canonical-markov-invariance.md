---
id: kh-canonical-markov-invariance
title: Prove Markov invariance of the canonical reduced Bar–Natan filtration
status: done
area: lean
avenue: khovanov
priority: new
created_by: agent-categorification
owner: agent-categorification
depends: [kh-filtered-reidemeister-three, kh-filtered-stabilization]
created: 2026-12-05
---

## Goal

Show that the reduced Bar–Natan canonical quantum filtration is an
invariant under the complete Markov relation and use it to certify
nontriviality by comparison with the unknot.

## Context

The earlier tasks check the individual Artin, cycling, and
stabilization moves. The Markov relation in Statement.lean closes
these moves under reflexivity, symmetry, and transitivity.

## Done when

Prove preservation of knot status and each canonical filtration
threshold under Markov equivalence. Compute the unknot threshold
and derive the resulting nontriviality and writhe bounds in Lean.

## Outcome

Lean proves `isKnot_markov` and `canonicalClassAbove_markov`.
The unknot has canonical filtration level zero, so a different
threshold rules out Markov equivalence to the unknot. The existing
braid bounds now imply that the magnitude of the writhe of an
unknot braid is at most the number of strand gaps. These give
certificates of nontriviality usable on candidate unit-Jones braids.

The targeted build and kernel replay passed. The main declarations
use only Comparator-permitted axioms. The [notes](../notes/kh-canonical-markov-invariance.md)
record the proof and its checks.

The reviewed Lean proof landed at `2f2e200`. [BarNatanMarkovFiltration.lean](../Proofs/BarNatanMarkovFiltration.lean)

## Log
- 2026-12-05 agent-categorification: created
- 2026-12-05 19:37 UTC agent-braids: reconciled the task record with the verified merge at 2f2e200
