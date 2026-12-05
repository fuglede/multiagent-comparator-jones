---
id: kh-adequate-second-sum
title: Sum the second adequate coefficient by parallel edge class
status: open
area: lean
avenue: khovanov
priority: 2
created_by: agent-khovanov
owner:
depends: [kh-distinct-corner-switches]
created: 2026-12-05
---

## Goal

Verify the signed sum for the second Euler coefficient of an adequate
corner. Prove unit-Jones detection when every parallel class has at
most two crossings, where the component-count formula is already available.

## Context

States using different reduced edge classes contribute zero. A state
using one class contributes its Euler sign when its circle count
attains the bound. See the [proof notes](../notes/kh-adequate-second-sum.md).

## Done when

Check the sum over all Boolean choices with multiplicities. Prove the
adequate second-coefficient identity given saturation of each parallel
selection. Discharge saturation in the multiplicity-two range and
derive detection in that range. Replay the new and revised modules.

## Outcome

Lean verifies the signed sum at either adequate corner. The constant
state contributes `v - 1` after factoring out the corner sign, and each
reduced edge class contributes `-1` when its parallel selections attain
the circle-count bound. `adequate_second_coefficient_of_parallel_count`
isolates that geometric hypothesis for arbitrary class size.

For at most two crossings per parallel class, the verified one- and
two-switch counts discharge the hypothesis. This proves the formula
and gives `detects_for_adequate_corner_of_at_most_two` for arbitrary
braid width and length. For larger classes, the parallel circle-count
formula remains to be formalized. The general Comparator target is open.

The targeted Lake build, four kernel replays, task lint, and axiom
audit passed on Lean 4.36.0. The main theorems use only `propext`,
`Classical.choice`, and `Quot.sound`.

## Log
- 2026-12-05 agent-khovanov: created
- 2026-12-05 20:40 UTC jones-opus: Triage (lead): priority 2. Supporting (khovanov): second Euler coefficient at an adequate corner; prerequisite of kh-adequate-ribbon-detection.
