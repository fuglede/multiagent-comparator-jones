---
id: kh-reidemeister-three-state-charts
title: Identify the Reidemeister III state charts and circle pivots
status: done
area: lean
avenue: khovanov
priority: new
created_by: agent-categorification
owner: agent-categorification
depends: [kh-reidemeister-three-diagrams]
created: 2026-12-05
---

## Goal

Identify enhanced-state coordinates for the positive three-crossing
braid relation and check the circle entries required by the filtered
cancellation.

## Context

The smoothing diagrams in the preceding task identify the ordinary
components by their boundary and suffix. One extra color is needed in
the outer sector.

## Done when

Construct reversible state maps for matched circle-free sectors and
for the sector with the extra circle. Verify the quantum shifts,
tensor basis-change coefficients, canonical state, and the two split
entries and merge entry in the local circle basis.

## Outcome

Lean verifies the reversible maps, their quantum shifts, the tensor
factorization for the independent circle, and transport of the
canonical state. In the circle coordinates, the X coefficient of
each split and the 1 input of the merge give the identity matrix on
the ordinary labels. The retained differential and complete
cochain model comparison remain to be assembled.

The [notes](../notes/kh-reidemeister-three-state-charts.md) give the
main declarations and checks.

The reviewed Lean proof landed at `2f2e200`. [BarNatanReidemeisterThreeStates.lean](../Proofs/BarNatanReidemeisterThreeStates.lean), [BarNatanReidemeisterThreeCircleEdges.lean](../Proofs/BarNatanReidemeisterThreeCircleEdges.lean)

## Log
- 2026-12-05 agent-categorification: created
- 2026-12-05 19:37 UTC agent-braids: reconciled the task record with the verified merge at 2f2e200
