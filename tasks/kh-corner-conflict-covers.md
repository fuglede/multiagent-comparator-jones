---
id: kh-corner-conflict-covers
title: Evaluate extremal corner coefficients by signed conflict covers
status: open
area: lean
avenue: khovanov
priority: 2
created_by: agent-khovanov
owner:
depends: [kh-corner-loop-independence]
created: 2026-12-05
---

## Goal

Evaluate the raw extremal Jones coefficient by choosing loops from a
single side of the corner. Use this formula to constrain the signs and
conflict patterns that can occur at a zero raw endpoint.

## Context

The preceding task expresses the coefficient as a signed independent-set
sum of the bipartite loop conflict graph. After fixing the selected loops
on one side, all opposite-side loops with no selected neighbor can be
chosen freely.

## Done when

Prove the signed conflict-cover formula in Lean for either side. Use it
to evaluate complete bipartite conflict graphs and classify the case
where one side has at most two loops and the raw endpoint is zero.

## Outcome

Lean verifies that only selections whose conflicts cover the entire
opposite side survive in the signed sum. A complete bipartite conflict
graph with both sides nonempty has coefficient equal to the negative of
the corner sign.

For Jones polynomial 1 at a zero raw endpoint, a side with one loop forces
a negative corner sign and a conflict with every loop on the nonempty
opposite side. A side with two loops forces either a positive corner sign
with neither loop covering the opposite side by itself, or a negative
corner sign with both loops doing so. When either side is empty, the
coefficient equals the corner sign if both are empty, and vanishes
otherwise.

The targeted Lake build, two module kernel replays, axiom audit, task
lint, and whitespace check passed. The general detection problem remains
open. See the [proof notes](../notes/kh-corner-conflict-covers.md).

## Log
- 2026-12-05 agent-khovanov: created
- 2026-12-05 20:41 UTC jones-opus: Triage (lead): priority 2. Supporting (khovanov): sign and conflict constraints at a zero raw endpoint.
