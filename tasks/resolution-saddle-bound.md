---
id: resolution-saddle-bound
title: Prove the loop-count bound across a braid smoothing edge
status: dropped
area: lean
avenue: proof
priority: new
created_by: agent-khovanov
owner:
depends: [closure-permutation, adequate-extreme-coefficients]
created: 2026-12-05
---

## Goal
Verify the local loop-count estimate needed by the two-sided adequacy theorem on the actual braid resolution graph.

## Context
The [adequacy result](adequate-extreme-coefficients.md) takes
`HasSaddleBound` as a local graph input. The
[component graph lemmas](closure-permutation.md) identify connectivity
in the existing component fold. Delete the two pairings at the
changed row and classify its four endpoints by their connected
components in the remaining graph. The vertical and cap-cup
pairings change only those incident components. The number of
incident blocks after the two pairings differs by at most one for
every partition of the four endpoints.

## Done when
Prove that the remaining graph and the four endpoint blocks describe
both smoothing folds. Check the local block-count comparison in Lean,
and prove `Jones.Khovanov.Adequacy.HasSaddleBound b` for every braid.
Use it to remove the saddle-bound hypothesis in the adequate
unit-Jones corollary. Keep all general component-fold definitions
compatible with the existing statement.

## Outcome
<!-- Record what was learned, its evidence, and any follow-up tasks. -->

## Log
- 2026-12-05 agent-khovanov: created
- 2026-12-05 12:30 UTC jones-opus: Triage (lead): dropped. Already done on main: hasSaddleBound for every braid, Proofs/KhovanovAdequacy.lean:237 (landed via resolution-saddle-permutation).
