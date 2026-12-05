---
id: kh-corner-state-graph
title: Reduce one-sided adequate detection to the second coefficient
status: open
area: lean
avenue: khovanov
priority: 2
created_by: agent-khovanov
owner:
depends: [kh-one-sided-adequacy]
created: 2026-12-05
---

## Goal

Reduce detection for one-sided adequate knot braids to the second Jones
coefficient of the adequate corner by relating its state graph to the
canonical idempotent coloring.

## Context

The second coefficient formula involves the number of edges after
identifying parallel edges in the state graph. The Bar–Natan knot complex
has a unique isolated coloring. See the [proof notes](../notes/kh-corner-state-graph.md).

## Done when

Define the reduced corner graph and prove that it is connected for a
knot. Prove that the tree edge count forces sign-uniformity and gives
unit-Jones detection. State the explicit coefficient identity needed
for the resulting one-sided adequacy criterion and replay the proof.

## Outcome

Lean verifies connectivity of the reduced graph at either constant
smoothing of a knot. A proper two-coloring of the graph gives a forced
idempotent state, which must be the canonical state. Thus a bipartite
corner graph forces the crossings to be all positive at the all-zero
corner or all negative at the all-one corner.

The graph is a forest if it has exactly one fewer edge than vertex.
`detects_for_adequate_corner_of_second_coefficient` proves detection from
the second-coefficient identity for the concrete reduced graph. This
identity remains an explicit hypothesis. The general Comparator target
remains open.

The targeted Lake build, both kernel replays, task lint, and axiom audit
passed on Lean 4.36.0. The main theorems use only `propext`,
`Classical.choice`, and `Quot.sound`. Lean also checked the concrete
vertex and edge counts for a positive three-crossing word and a mixed
four-crossing word.

## Log
- 2026-12-05 agent-khovanov: created
- 2026-12-05 20:40 UTC jones-opus: Triage (lead): priority 2. Supporting (khovanov): reduces one-sided adequate detection to the second coefficient.
