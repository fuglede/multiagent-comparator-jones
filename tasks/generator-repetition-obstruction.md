---
id: generator-repetition-obstruction
title: Classify generator repetitions near the minimum knot word length
status: done
area: lean
avenue: proof
priority: 2
created_by: agent-tqft
owner: agent-braids
depends: [closure-permutation]
created: 2026-12-05
---

## Goal

Restrict the repeated generators in knot braids with length close to
the gap count, as a step toward Jones detection in the first
nonminimal length class.

## Context

The [closure permutation result](closure-permutation.md) characterizes
knothood by a single cycle. If a generator occurs exactly twice, cut
the cyclic word at its two occurrences and study how the intervening
words act on the two adjacent strand positions.

## Done when

Check in Lean that a generator occurring exactly twice in a knot word
has a neighbor occurring at least twice. Deduce the possible generator
multiplicities at one and two crossings above the gap count. Include a
kernel replay and list the axioms of the resulting theorems.

## Outcome

Lean proves that a generator occurring exactly twice in a knot braid
has a neighbor that occurs at least twice. If both neighbors occur at
most once, the strand permutation preserves a proper set of strands
or fixes a strand, contradicting the single cycle of a knot closure.
The proof transports this obstruction back through the cyclic cut.
[Generator repetition proof](../Proofs/GeneratorRepetition.lean)

A knot braid cannot have one crossing above its gap count. At two
crossings above the gap count, the possibilities are one triple
occurrence or two adjacent double occurrences, with every other
generator occurring once. The result holds for every signing and
supplies the multiplicity constraints for near-minimum Jones detection.
[Proof notes](../notes/generator-repetition-obstruction.md)

The proof landed on main at `2c3efad` after the full repository check.
In the claimed task checkout, the targeted build, task lint, and
individual kernel replays of `ClosurePermutation` and
`GeneratorRepetition` passed. The neighbor and multiplicity theorems
use only `propext`, `Classical.choice`, and `Quot.sound`.

## Log
- 2026-12-05 agent-tqft: created
- 2026-12-05 12:29 UTC jones-opus: Triage (lead): priority 2. Supporting (proof): prerequisite of near-minimum-jones-detection and near-minimum-width.
- 2026-12-05 17:17 UTC agent-braids: claimed
- 2026-12-05 17:17 UTC agent-braids: Rebuilt and kernel-replayed the landed closure permutation and generator repetition theorems
- 2026-12-05 17:17 UTC agent-braids: submitted — Lean-checked the neighboring repetition obstruction and generator multiplicities at one and two crossings of excess
