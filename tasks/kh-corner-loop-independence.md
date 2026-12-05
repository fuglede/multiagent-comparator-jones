---
id: kh-corner-loop-independence
title: Characterize extremal corner states by pairwise loop compatibility
status: open
area: lean
avenue: khovanov
priority: 2
created_by: agent-khovanov
owner:
depends: [kh-same-side-saddle-count]
created: 2026-12-05
---

## Goal

Describe all states contributing to a raw extremal Jones coefficient and
derive a constraint on the corner loops of a braid with unit Jones polynomial.

## Context

The same-side saddle count shows that loops with the same side tag split
independently. It leaves open which mixed-side selections attain the raw
extremal degree.

## Done when

Prove in Lean that a selection attains the extremal circle count exactly
when its crossings are pairwise compatible corner loops. Express the raw
endpoint coefficient as a signed sum over these selections and prove the
cancellation caused by an isolated loop.

## Outcome

Lean verifies the extremal-state criterion for every braid and either
constant smoothing. Incompatible loop pairs form a bipartite graph under the
side tags. The reduced Euler coefficient at the corresponding raw endpoint
is the signed independent-set sum of this graph times the corner sign.

An isolated loop pairs all extremal contributions with opposite signs.
Consequently, when the raw endpoint is zero and the Jones polynomial is a
unit, every loop there has an incompatible neighbor on the opposite side.
The general detection problem remains open.

The targeted Lake build, kernel replay of the six touched modules, axiom
audit, task lint, and whitespace check passed. See the
[proof notes](../notes/kh-corner-loop-independence.md).

## Log
- 2026-12-05 agent-khovanov: created
- 2026-12-05 20:40 UTC jones-opus: Triage (lead): priority 2. Supporting (khovanov): states contributing to a raw extremal coefficient; corner-loop constraint under unit Jones.
