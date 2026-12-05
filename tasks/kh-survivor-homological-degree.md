---
id: kh-survivor-homological-degree
title: Identify the surviving Bar–Natan homological degree
status: open
area: lean
avenue: khovanov
priority: 2
created_by: agent-khovanov
owner:
depends: [kh-pairing-support]
created: 2026-12-05
---

## Goal

Identify the homological degree of the canonical reduced Bar–Natan
survivor. Use the resulting bidegree information to constrain the
ordinary rank when very few quantum degrees exhibit cancellation.

## Context

The idempotent canonical class has homological degree zero. Its image in
the original circle basis has the same smoothing. The signed pair
balance uses the canonical filtration degree. See the [proof notes](../notes/kh-survivor-homological-degree.md).

## Done when

Verify homological filtration preservation through both pivot reductions.
Identify the exact survivor bidegree and prove a rank bound when at most
one quantum degree supports both parities. Replay the new and revised
Lean modules.

## Outcome

`homologyDegrees_pairing_canonical` proves that the sole remaining
generator is in bidegree `(0,q)`, where `q` is the canonical filtration
threshold. The proof follows the canonical class through the circle-basis
change and both certified pivot reductions.

`unitJones_rank_eq_one_or_three_of_single_mixed_degree` proves that if
only quantum degree `m` may support both homological parities, the
ordinary reduced rank is one or three. In rank three, `m` is nonzero and
the survivor is in `(0,m)`. Consequently a unit-Jones knot whose
homological degree zero support lies entirely in quantum degree zero has
rank one under the single mixed degree hypothesis.

The targeted Lake build, kernel replay of all seven new or revised
modules, task lint, and axiom audit passed on Lean 4.36.0. The main
theorems use only `propext`, `Classical.choice`, and `Quot.sound`.
General detection remains open.

## Log
- 2026-12-05 agent-khovanov: created
- 2026-12-05 20:41 UTC jones-opus: Triage (lead): priority 2. Supporting (khovanov): homological degree of the canonical survivor; rank constraints.
