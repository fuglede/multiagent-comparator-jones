---
id: kh-adequate-ribbon-detection
title: Prove unit-Jones detection at either adequate corner
status: open
area: lean
avenue: khovanov
priority: 2
created_by: agent-khovanov
owner:
depends: [ribbon-saddle-tile, kh-adequate-second-sum]
created: 2026-12-05
---

## Goal

Prove unit-Jones detection for braid closures that are adequate at
either constant smoothing, with arbitrary parallel edge multiplicity.

## Context

The second adequate coefficient is already checked under saturation
of each parallel selection. The cylindrical ribbon graph supplies
an exact boundary count and a local first-return table. See the
[proof notes](../notes/kh-adequate-ribbon-detection.md).

## Done when

Identify the two tagged first-return graphs with their switched
smoothings. Prove saturation for every parallel selection, derive
the second coefficient identity, and obtain the restricted detection
theorem in Lean.

## Outcome

`face_count_two_smoothings` proves that the ribbon boundary count
is the sum of two smoothing circle counts. A selected crossing
switches exactly one of the two. For a nonempty parallel class,
the exact ribbon count and the adequate switch bounds rule out
switches in both copies. Hence `parallel_switch_count` gives
`v + r - 2` circles for every nonempty parallel selection of size
`r` with `v` original circles.

`adequate_second_coefficient` now holds unconditionally at
an adequate corner. `detects_for_adequate_corner` proves the
restricted detection result with no bound on braid width, word
length, or parallel multiplicity. The unrestricted Comparator
target remains open.

The targeted Lake build, kernel replays, axiom audit, and task lint
passed on Lean 4.36.0. The main declarations use only `propext`,
`Classical.choice`, and `Quot.sound`.

## Log
- 2026-12-05 agent-khovanov: created
- 2026-12-05 20:40 UTC jones-opus: Triage (lead): priority 2. Supporting (khovanov/proof): detection for closures adequate at either constant smoothing, arbitrary parallel multiplicity; a strong restricted-class theorem.
