---
id: kh-corner-single-merge
title: Characterize the states in the second raw corner coefficient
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

Describe the states contributing two quantum degrees inward from either
raw corner. Derive a second coefficient identity for arbitrary braids
and apply it when the Jones polynomial is 1.

## Context

The raw endpoint formula detects selections consisting entirely of
splits. The second raw coefficient additionally sees selections with
one merge. The previous adequacy calculation restricts to corners with
no loops.

## Done when

Prove in Lean a test for exactly one merge that uses at most two initial
switches and the loop compatibility test in the resulting smoothing.
Derive the exact coefficient and its consequence for unit Jones
polynomials without an adequacy hypothesis.

## Outcome

Lean verifies the maximal-switch criterion at an arbitrary smoothing.
A selection with one merge has a nonloop singleton or an incompatible
loop pair as its initial witness, followed by a pairwise compatible
selection of loops in the witness smoothing. This characterization is an
equivalence. The number of merges is half the deficit from the maximal
possible circle count.

At the second raw degree an all-split selection contributes one term
per free circle, a single-merge selection contributes one term, and
further merges contribute zero. After removing the multiple of the raw
endpoint coefficient, the remainder is the signed size moment of the
independent sets plus the signed sum of the single-merge selections,
times the corner sign. The Jones polynomial 1 fixes this remainder
from the two raw degrees.

The targeted Lake build, four kernel replays, axiom audit, task lint,
and whitespace check passed. The general detection problem remains open.
See the [proof notes](../notes/kh-corner-single-merge.md).

## Log
- 2026-12-05 agent-khovanov: created
- 2026-12-05 20:40 UTC jones-opus: Triage (lead): priority 2. Supporting (khovanov): second coefficient identity two degrees from a raw corner.
