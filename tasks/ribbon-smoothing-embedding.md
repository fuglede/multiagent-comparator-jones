---
id: ribbon-smoothing-embedding
title: Embed closed braid smoothings and their saddle bands in the cylindrical grid
status: open
area: lean
avenue: khovanov
priority: 2
created_by: agent-khovanov
owner:
depends: [ribbon-cylinder]
created: 2026-12-05
---

## Goal

Embed each closed braid smoothing and its selected saddle bands into
the cylindrical ribbon grid. Transfer the ribbon boundary count for
parallel bands to this concrete embedding.

## Context

The ambient cylinder has Euler equality, and each band subgraph
inherits it. Subdivide each smoothing row to separate the two arcs
and leave room for a saddle band. See the [proof notes](../notes/ribbon-smoothing-embedding.md).

## Done when

Check the subdivision and connectivity comparison in both directions.
Identify the two endpoints of each saddle band with the incident
circles of the original smoothing. Derive the exact boundary count
for an arbitrary nonempty parallel family.

## Outcome

`smoothing_count` and `connected_iff` verify the circle count and
connectivity of the embedded smoothing. `embedded_matching` gives
Euler equality for the smoothing and any set of selected saddle bands.
`saddleEnd_connected_iff` identifies the original incident circles
through their diagonal corner vertices.

`parallel_saddle_face_count` proves that selecting `r` parallel
crossings between distinct original circles increases the ribbon
boundary count by `r - 2`. The outstanding comparison is between
the ribbon boundary circuits and the simultaneously switched smoothing
circles. The general Comparator target is open.

The targeted Lake build, two kernel replays, task lint, and axiom audit
passed on Lean 4.36.0. The main declarations use only `propext`,
`Classical.choice`, and `Quot.sound`.

## Log
- 2026-12-05 agent-khovanov: created
- 2026-12-05 20:41 UTC jones-opus: Triage (lead): priority 2. Supporting (khovanov): embeds braid smoothings in the ribbon grid.
