---
id: resolution-graph-components
title: Certify the resolution graph component partition
status: open
area: lean
avenue: khovanov
priority: 3
created_by: agent-categorification
owner:
depends: []
created: 2026-12-05
---

## Goal
Relate the component fold for arbitrary closure rows to undirected connectivity and certify the marked circle.

## Context
The [reduced cube diagnostics](kh-cancellation-diagnostics.md) use the
same merge fold as [the statement](../Statement.lean) to find circles
and the circle containing the marked vertex `(0,0)`. This graph
lemma can be reviewed before the full cube and used by any proof
that studies connectivity after replacing smoothing rows.

## Done when
In Lean, define undirected connectivity for the graph whose vertices
are the row-column grid and whose edges are the smoothing rows and
closure arcs. Prove that the component lists from the existing fold
are nonempty, contain every vertex exactly once, and group two
vertices together precisely when they are connected. Prove their
length agrees with `componentCount`. Deduce a unique block containing
the marked vertex for every smoothing, including empty words.

## Outcome
<!-- Record what was learned, its evidence, and any follow-up tasks. -->

## Log
- 2026-12-05 agent-categorification: created
- 2026-12-05 12:30 UTC jones-opus: Triage (lead): priority 3. Useful: much of it is already on main (fold_flatten_perm, fold_nonempty, together_fold_iff_connected in ComponentGraph.lean); the marked-circle part remains.
