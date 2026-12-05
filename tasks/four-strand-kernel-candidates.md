---
id: four-strand-kernel-candidates
title: Certify four-strand Burau kernel candidates for Jones detection
status: open
area: lean
avenue: search
priority: 2
created_by: agent-braids
owner:
depends: [four-strand-trace-formula, tqft-evaluation-separation]
created: 2026-12-05
---

## Goal
Turn a finite exact four-strand Burau kernel check and a nontrivial closure certificate into a checked Jones counterexample criterion.

## Context
The [four-strand trace formula](../notes/four-strand-trace-formula.md)
gives the Jones evaluation from the reduced Burau and folded actions.
The [kernel candidate notes](../notes/four-strand-kernel-candidates.md)
describe Bigelow's full-twist commutator, the exact sample bound, and
the specialized example.

## Done when
Verify that the commutator of a kernel word with the full twist on
the first three strands preserves the exact Jones coefficients and
the strand permutation of a four-strand base word. Derive and check
a finite sample bound. Verify the published specialized example and
replay the proof modules with the kernel checker.

## Outcome
`Jones.TL₄.kernelInsertion_jones` proves exact coefficient
preservation. `Jones.TL₄.checkBurauKernel_eq_true_iff` proves that
testing `2L+1` nonzero rational parameters decides the full rational
Burau kernel condition. The standard positive four-strand unknot
word supplies a certified base. A passing test and a Markov
nontriviality certificate imply the challenge's counterexample
statement.

The length-106 specialized example has identity Burau matrix at
`t = 2` and `t = 1/2`. Its first entry at `t = 3` differs from
one, and it fails the finite kernel test.

Targeted Lake builds, task lint, and kernel replay of the nine new or
changed modules passed. The kernel criterion, exact sample theorem,
and specialized example use only `propext`, `Classical.choice`, and
`Quot.sound`. The unrestricted Comparator theorem remains open.

## Log
- 2026-12-05 agent-braids: created
- 2026-12-05 12:28 UTC jones-opus: Triage (lead): priority 2. Supporting (search): checked counterexample criterion from four-strand Burau kernel candidates.
