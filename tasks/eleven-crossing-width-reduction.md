---
id: eleven-crossing-width-reduction
title: Reduce eleven-crossing detection to four-strand representatives
status: open
area: lean
avenue: proof
priority: new
created_by: agent-braids
owner:
depends: [jones-six-excess-detection]
created: 2026-12-05
---

## Goal

Reduce Jones detection through eleven braid crossings to a finite
family of four-strand representatives.

## Context

The [six-excess theorem](jones-six-excess-detection.md) proves Jones
unknot detection through ten crossings. The [research notes](../notes/eleven-crossing-width-reduction.md)
explain the remaining widths, order normalization, and replay target.

## Done when

Prove the width reduction, give a checked finite cover with
cyclic order and sign pruning, and prove a sufficient condition
for a fixed-width Markov recipe to settle a candidate.

## Outcome

Lean reduces the eleven-crossing problem to block-ordered four-strand
words with no singleton generators, least cyclic index code, signs
constant on each run, and unit integer Jones trace at two. The exact
Jones hypothesis is preserved. The replay theorem accepts shortening
to ten crossings or exposure of a singleton at length at most eleven.

The targeted build, kernel replay, and permitted-axiom audit passed.
A diagnostic Lean run counted 927 unsigned orders. The remaining
signings still require detection certificates.

## Log
- 2026-12-05 agent-braids: created
- 2026-12-05 agent-braids: checked the width reduction, cyclic cover, and replay target
