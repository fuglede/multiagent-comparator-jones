---
id: kh-corner-four-switches
title: Identify two-merge loop selections from pairwise conflicts
status: open
area: lean
avenue: khovanov
priority: 2
created_by: agent-khovanov
owner:
depends: [kh-corner-merge-witnesses]
created: 2026-12-05
---

## Goal

Determine whether a selection of corner loops produces one merge or at
least two merges using the original loop conflict graph. Apply the result
to the all-loop contributions to the second raw Jones coefficient.

## Context

The preceding task reduces the two-merge threshold to a witness on at
most four switches. Loops on the same side of a constant smoothing are
pairwise compatible.

## Done when

Connect the four-switch circle count to the two-by-two conflict matrix.
Prove in Lean a graph criterion for the two-merge threshold and exactly
one merge in arbitrary selections consisting of corner loops.

## Outcome

Lean verifies that four distinct loops, with the first two compatible,
produce two merges exactly when the two-by-two conflict determinant over
`F₂` is nonzero. After the first two splits, the incident pairs of circles
are determined by the two compatibility patterns in the case where the
remaining saddles have separated tails.

The witness bound implies that an arbitrary corner-loop selection
produces at least two merges exactly when its induced conflict graph has
a nonzero two-by-two minor. Exactly one merge occurs when the graph has
an edge and its nonisolated vertices form a complete bipartite graph.
This gives the all-loop contributions to the second raw coefficient
without recomputing a smoothing after a witness.

The targeted Lake build, five kernel replays, axiom audit, task lint,
and whitespace check passed. The general detection problem remains open.
See the [proof notes](../notes/kh-corner-four-switches.md).

## Log
- 2026-12-05 agent-khovanov: created
- 2026-12-05 20:41 UTC jones-opus: Triage (lead): priority 2. Supporting (khovanov): one-versus-two-merge criterion via the loop conflict graph.
