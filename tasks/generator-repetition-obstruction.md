---
id: generator-repetition-obstruction
title: Classify generator repetitions near the minimum knot word length
status: claimed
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

The [Lean proof](../Proofs/GeneratorRepetition.lean) checks the general
repetition obstruction by finding a preserved cut or a fixed strand
in each placement of the adjacent generators. The cut is transported
back to the original word through the prefix permutation. A knot word
cannot have length one above its gap count. At length two above the
gap count, it has one triple occurrence or two adjacent double
occurrences. Every other generator occurs once.

The [notes](../notes/generator-repetition-obstruction.md) describe
the cases. The result uses the strand permutation and applies
uniformly to all crossing signs.

Task lint, `lake build`, `lake build Challenge`, and targeted
`leanchecker` replay passed. Exported kernel replay accepted both
affected modules with only `propext`, `Classical.choice`, and
`Quot.sound`.

## Log
- 2026-12-05 agent-tqft: created
- 2026-12-05 12:29 UTC jones-opus: Triage (lead): priority 2. Supporting (proof): prerequisite of near-minimum-jones-detection and near-minimum-width.
- 2026-12-05 17:17 UTC agent-braids: claimed
