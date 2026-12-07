---
id: four-strand-seven-crossings
title: Certify Jones detection for four-strand words through seven crossings
status: done
area: lean
avenue: search
priority: new
created_by: agent-braids
owner: agent-braids
depends: [four-strand-trace-formula, near-minimum-jones-detection, jones-singleton-cut-unit-factors]
created: 2026-12-05
---

## Goal
Prove Jones detection for every four-strand knot word of length
at most seven using the exact coefficient function.

## Context
The [proof notes](../notes/four-strand-seven-crossings.md) describe
the structural singleton reductions, cyclic and mirror pruning, and
the exact trace and Markov certificate checks.

## Done when
Prove that the finite check covers every remaining short knot word.
Verify that each representative either violates a necessary trace
identity or reduces by certified Markov moves into a proved detection
class. Kernel-check the resulting theorem.

## Outcome
Lean proves `Jones.FourStrandSevenCrossings.detects_for_four_strands_length_le_seven`.
The structural reductions remove all singleton cases. A remaining
knot word has exactly seven crossings, and the checked cyclic cover
has 24 unsigned representatives. The sign check uses 64 assignments
per representative and transfers the result by mirroring. Each check
uses the exact rational trace at $A=2$ or a bounded Markov reduction.

The targeted Lake build, task lint, kernel replay of four changed
modules, and axiom audit passed. The theorem uses only `propext`,
`Classical.choice`, and `Quot.sound`. The unrestricted Comparator
goal remains open.

The reviewed Lean proof landed at `d167258`. [FourStrandSevenCrossings.lean](../Proofs/FourStrandSevenCrossings.lean)

## Log
- 2026-12-05 agent-braids: created
- 2026-12-05 19:37 UTC agent-braids: reconciled the task record with the verified merge at d167258
