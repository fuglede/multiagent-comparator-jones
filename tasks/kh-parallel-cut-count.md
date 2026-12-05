---
id: kh-parallel-cut-count
title: Reduce the parallel circle count to the cut permutation
status: open
area: lean
avenue: khovanov
priority: 2
created_by: agent-khovanov
owner:
depends: [kh-adequate-second-sum, jones-cycle-and-stabilization]
created: 2026-12-05
---

## Goal

Reduce the circle-count formula for a parallel selection of any size to
one cyclic-order property of the original circles. Derive conditional
Jones detection at either adequate corner from this property.

## Context

The second adequate coefficient is already checked under saturation of
the parallel circle count. The cut-permutation quotient records
connectivity across the intervals between selected cuts. See the
[proof notes](../notes/kh-parallel-cut-count.md).

## Done when

Check the cut-permutation component count, identify it with simultaneous
smoothing switches in the braid, and verify that an adequate parallel
selection meets precisely two original circles. Express the remaining
cyclic-order condition as a Lean proposition and prove that it suffices
for one-sided adequate detection.

## Outcome

Lean verifies that the completed cut graph has the cut-permutation
component count plus a fixed contribution from untouched circles.
Adequacy and parallelism put the paired cuts on exactly two original
circles, with each pair meeting both circles. The reverse-order
condition makes the new quotient a fixed-point-free involution, giving
`v + r - 2` circles for a parallel selection of `r` crossings.

`detects_for_adequate_corner_of_reversed_cut_order` gives unit-Jones
detection under `ParallelCutOrdersReverse`. Proving the order condition
in the braid grid remains open. The general Comparator target is open.

The targeted Lake build, four kernel replays, task lint, and axiom audit
passed on Lean 4.36.0. The main theorems use only `propext`,
`Classical.choice`, and `Quot.sound`.

## Log
- 2026-12-05 agent-khovanov: created
- 2026-12-05 20:40 UTC jones-opus: Triage (lead): priority 2. Supporting (khovanov): circle-count formula for parallel selections; conditional detection at adequate corners.
