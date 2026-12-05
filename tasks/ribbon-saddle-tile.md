---
id: ribbon-saddle-tile
title: Verify the boundary transitions of a braid smoothing tile
status: open
area: lean
avenue: khovanov
priority: 2
created_by: agent-khovanov
owner:
depends: [ribbon-smoothing-embedding]
created: 2026-12-05
---

## Goal

Compute the ribbon boundary first returns for the embedded braid
smoothing. Prove that restricting the calculation to row interfaces
preserves the boundary circuit count.

## Context

The cylindrical embedding preserves the original smoothing
connectivity and places each saddle in one three-step tile. The
[proof notes](../notes/ribbon-saddle-tile.md) describe the boundary
comparison.

## Done when

Check all four active entry ports with and without a saddle, and
lift the transitions to arbitrary tiles. Cover untouched columns
and the closure seam. Prove every dart reaches an interface and
identify the boundary count with the first-return count.

## Outcome

Lean verifies that the local saddle switches one of the two
directions relative to the alternating strand orientation. The
finite first-visit check includes every dart and all four tile
configurations. The concrete embedding proof gives the same
transition at any active pair, keeps untouched columns vertical, and
handles both directions across the seam.

`grid_firstVisit_some` shows that every dart in the entire
cylindrical subdivision reaches a row interface. Consequently
`face_count_eq_return_count` computes the boundary count using only
the first-return edges. The remaining adequacy step is to identify
the two sets of first-return edges with the switched smoothing graphs
and apply the switch bound. The general Comparator target is open.

The targeted Lake build, kernel replays, task lint, and axiom audit
passed on Lean 4.36.0. The main declarations use only `propext`,
`Classical.choice`, and `Quot.sound`.

## Log
- 2026-12-05 agent-khovanov: created
- 2026-12-05 20:41 UTC jones-opus: Triage (lead): priority 2. Supporting (khovanov): ribbon boundary first returns; prerequisite of kh-adequate-ribbon-detection.
