---
id: ribbon-euler-deficit
title: Prove the ribbon subgraph Euler bound
status: open
area: lean
avenue: proof
priority: 2
created_by: agent-khovanov
owner:
depends: []
created: 2026-12-05
---

## Goal

Prove that a finite ribbon graph satisfying Euler equality certifies
the same equality for each of its band subgraphs. Use it to count
boundary circuits when attaching a parallel family of bands.

## Context

The adequate second-coefficient argument requires the saturated
smoothing count for arbitrary parallel selections. A ribbon subgraph
provides a discrete route to the necessary planarity argument. The
[proof notes](../notes/ribbon-euler-deficit.md) describe the application.

## Done when

Define ribbon rotations, partial band matchings, and boundary circuits
using finite permutations. Check the Euler change for a single band,
its monotonicity under arbitrary band deletion, and the parallel-band
boundary count. Replay the affected Lean modules.

## Outcome

Lean proves that band insertion increases the Euler deficit by two
exactly when it joins two boundary circuits of the same graph component.
It preserves the deficit in every other case. The deficit starts at
zero and cannot increase under deletion.

`face_count_add_parallel` applies Euler equality to a family of bands
joining two distinct original graph components. The first band merges
two boundary circuits, and each later band splits a circuit. For `r`
bands the resulting boundary count is the original count plus `r - 2`,
written in Lean as a natural-number equality without subtraction.

To apply this result to a braid state, certify Euler equality of an
ambient cylindrical grid and compare its ribbon boundary circuits
with smoothing circles. The general Comparator target is open.

The targeted Lake build, two kernel replays, task lint, and axiom audit
passed on Lean 4.36.0. The main declarations use only `propext`,
`Classical.choice`, and `Quot.sound`.

## Log
- 2026-12-05 agent-khovanov: created
- 2026-12-05 20:41 UTC jones-opus: Triage (lead): priority 2. Supporting (proof): ribbon-graph Euler lemma behind the parallel saddle counts.
