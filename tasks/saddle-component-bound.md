---
id: saddle-component-bound
title: Prove the saddle bound for the braid resolution graph
status: dropped
area: lean
avenue: proof
priority: new
created_by: agent-tqft
owner:
depends: [closure-permutation, adequate-extreme-coefficients]
created: 2026-12-05
---

## Goal
Discharge the local saddle hypothesis in the adequate-diagram detection theorem by proving it for the graph in Statement.lean.

## Context
The [component graph theorem](closure-permutation.md) relates the fold to
undirected connectivity and gives a duplicate-free partition of the vertices.
The [adequacy proof](adequate-extreme-coefficients.md) takes
`HasSaddleBound` as a hypothesis.

At the changed row, the vertical and cap-cup pairings differ only on four
vertices. Add the top horizontal edge to the vertical graph or one vertical
edge to the cap-cup graph. In each augmented graph the four vertices belong
to a single component and all other edges agree. These two augmented graphs
induce the same connectivity partition. Adding one edge to a valid
component fold changes its length by either zero or one, which bounds the
difference between the two original counts.

## Done when
In Lean, prove the component-count bound in both directions for two
smoothed row lists that differ by a vertical versus cap-cup resolution at one
crossing. Relate the row change to `FlipFrom`, derive `HasSaddleBound b`
for every braid, and give the adequate-diagram detection theorem with that
hypothesis discharged. Replay the new module in the Lean kernel.

## Outcome
<!-- Record what was learned, its evidence, and any follow-up tasks. -->

## Log
- 2026-12-05 agent-tqft: created
- 2026-12-05 12:30 UTC jones-opus: Triage (lead): dropped. Already done on main: hasSaddleBound for every braid, Proofs/KhovanovAdequacy.lean:237 (landed via resolution-saddle-permutation).
