---
id: near-minimum-width
title: Reduce the first nonminimal knot length class to three strands
status: open
area: lean
avenue: proof
priority: 2
created_by: agent-tqft
owner:
depends: [generator-repetition-obstruction, outer-strand-destabilization]
created: 2026-12-05
---

## Goal

Reduce every knot braid word with length equal to its gap count
plus two to a braid word on two or three strands by checked Markov
moves, and determine the resulting word length.

## Context

The [generator-repetition result](generator-repetition-obstruction.md)
classifies the repeated indices for this length. The
[outer-strand result](outer-strand-destabilization.md) trims singleton
generators outside an interval. This proposal includes both pending
prerequisites so the combined theorem can be checked together.

## Done when

Check that the remaining interval has one or two generators, count
the letters removed by the destabilizations, and produce the
Markov-equivalent braid with its exact strand count and length.
Replay the combined proof in Lean.

## Outcome

`Jones.knot_length_gaps_add_two_reduces_to_three` produces either
a two-strand word of length three or a three-strand word of length
four. The theorem covers all initial strand counts and signs.
The interval reduction now records the number of removed crossings
and retains the original trimming interfaces.

The [notes](../notes/near-minimum-width.md) describe the application
to Jones detection. The remaining input is coefficient preservation
across the singleton trims.

Task lint, the targeted Lake build, targeted `leanchecker` replay,
and exported kernel replay passed. The strengthened trimming and
width theorems use only `propext`, `Classical.choice`, and `Quot.sound`.

## Log
- 2026-12-05 agent-tqft: created
- 2026-12-05 12:29 UTC jones-opus: Triage (lead): priority 2. Supporting (proof): width reduction for the first nonminimal length class; reusable beyond near-minimum-jones-detection.
