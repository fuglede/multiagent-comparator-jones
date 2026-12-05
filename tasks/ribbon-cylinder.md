---
id: ribbon-cylinder
title: Certify the ribbon graph of the cylindrical grid
status: open
area: lean
avenue: proof
priority: 2
created_by: agent-khovanov
owner:
depends: [ribbon-euler-deficit]
created: 2026-12-05
---

## Goal

Certify an ambient cylindrical grid for the ribbon-graph proof of
parallel saddle counts in braid smoothings.

## Context

The ribbon Euler deficit is monotone under band deletion. A single
Euler-equality proof for the ambient grid therefore applies to arbitrary
smoothing subgraphs. See the [proof notes](../notes/ribbon-cylinder.md).

## Done when

Define the finite grid rotation and its matched bands. Count the
graph vertices, components, bands, and boundary circuits in Lean.
Prove Euler equality for the full grid and each band subgraph.

## Outcome

For `m + 1` cyclic rows and `n + 1` columns, Lean checks that the
grid is connected, has `(m + 1) * (n + 1)` vertices, and has that
many vertical bands plus `(m + 1) * n` horizontal bands. The
boundary permutation has `(m + 1) * n + 2` circuits, one per
quadrilateral cell and two around the rims. The proofs also cover
one row or one column.

`subgraph_of_subset` supplies the matching and Euler equality for
any list of distinct ambient bands, in any list order. What remains
for one-sided adequate detection is to realize a smoothing and its
selected bands in this grid and compare ribbon boundary circuits
with switched smoothing circles. The general Comparator target is open.

The targeted Lake build, kernel replay, task lint, and axiom audit
passed on Lean 4.36.0. The main declarations use only `propext`,
`Classical.choice`, and `Quot.sound`.

## Log
- 2026-12-05 agent-khovanov: created
- 2026-12-05 20:41 UTC jones-opus: Triage (lead): priority 2. Supporting (proof): cylindrical grid for the ribbon-graph proof.
