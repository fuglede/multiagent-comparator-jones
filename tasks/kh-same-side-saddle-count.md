---
id: kh-same-side-saddle-count
title: Count same-side saddle switches in nonadequate braid smoothings
status: open
area: lean
avenue: khovanov
priority: 2
created_by: agent-khovanov
owner:
depends: [kh-adequate-ribbon-detection]
created: 2026-12-05
---

## Goal

Compute the circle count for switches on one side of an arbitrary
braid smoothing. Use the formula to constrain extremal cancellation
at nonadequate corners of unit-Jones knot braids.

## Context

The ribbon boundary count is the sum of the two tagged smoothing
counts. The cylinder gives Euler equality for every selected band
subgraph. See the [proof notes](../notes/kh-same-side-saddle-count.md).

## Done when

Project the augmented ribbon graph to the smoothing with its saddle
diagonals. Derive the exact same-side switch count and its maximal
case. Identify the contributions at the raw extremal degree and
prove the same-side loop cancellation in Lean.

## Outcome

`same_side_switch_count` proves that the switched circle count is
`v + r - 2*(v - c)`, where `v` is the old circle count,
`r` is the number of switches, and `c` counts components after
adding the saddle diagonals to the old smoothing. Among same-side
selections, the maximal count `v + r` occurs exactly when every
selected crossing is a loop in the old state graph.

`corner_endpoint_coefficient_of_same_side_loops` gives zero at
the raw extremal degree when the corner has loops and all lie on
one side. If the corner has no loops, it gives the corner sign.
`opposite_loop_sides_of_unit_at_zero_endpoint` shows that a
nontrivial unit-Jones knot braid with raw corner degree zero has
loops on both sides at that corner. The unrestricted Comparator
target remains open.

The targeted Lake build, kernel replays, axiom audit, and task lint
passed on Lean 4.36.0. The main declarations use only `propext`,
`Classical.choice`, and `Quot.sound`.

## Log
- 2026-12-05 agent-khovanov: created
- 2026-12-05 20:40 UTC jones-opus: Triage (lead): priority 2. Supporting (khovanov): circle count for same-side switches at nonadequate corners.
