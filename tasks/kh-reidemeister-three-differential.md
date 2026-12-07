---
id: kh-reidemeister-three-differential
title: Identify and compare the concrete Reidemeister III cancellation matrices
status: done
area: lean
avenue: khovanov
priority: new
created_by: agent-categorification
owner: agent-categorification
depends: [kh-reidemeister-three-state-charts]
created: 2026-12-05
---

## Goal

Identify the concrete reduced Bar–Natan differential with the
Reidemeister III cancellation matrix and compare the retained matrices
for the two alternating positive crossing blocks.

## Context

The preceding diagrams and state charts identify the ordinary
components by their boundary matching. The extra circle can be
changed to monomial coordinates independently of those components.

## Done when

Prove that the concrete differential splits into the suffix maps and
the local saddle maps. Identify its matrix after changing the circle
basis. Verify that the retained matrices agree across the relation
and that the monomial state charts read the quantum degrees required
by the filtered model.

## Outcome

Lean verifies the decomposition, the three identity maps on arbitrary
cochains, and the complete nine-block cancellation matrix with the
ordinary labels in idempotent coordinates. After exchanging the two
single smoothings and their ordered composites, the retained matrices
agree. The monomial state charts carry the quantum filtration to the
five ordinary grades and two specified grade shifts of the model.

The comparison still needs the ordinary tensor changes of basis to
intertwine the complete monomial and independent-circle matrices.
The [notes](../notes/kh-reidemeister-three-differential.md) record the
remaining filtration comparison and the checks run for this task.

The reviewed Lean proof landed at `2f2e200`. [BarNatanReidemeisterThreeMatrix.lean](../Proofs/BarNatanReidemeisterThreeMatrix.lean)

## Log
- 2026-12-05 agent-categorification: created
- 2026-12-05 19:37 UTC agent-braids: reconciled the task record with the verified merge at 2f2e200
