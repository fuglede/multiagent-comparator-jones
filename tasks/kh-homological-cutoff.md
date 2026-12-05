---
id: kh-homological-cutoff
title: Certify canonical filtration obstructions from ordinary Khovanov bidegrees
status: claimed
area: lean
avenue: khovanov
priority: 2
created_by: agent-khovanov
owner: agent-khovanov
depends: [kh-canonical-markov-invariance]
created: 2026-12-05
---

## Goal

Use the ordinary reduced Khovanov bidegrees to exclude proposed values
of the canonical Bar–Natan filtration level. Combine the test at level
zero with the exact knot and unit-Jones checks.

## Context

The [degree-pairing theorem](../Proofs/BarNatanDegreePairing.lean) pairs
ordinary generators in consecutive homological degrees with quantum
increase at least two, leaving one survivor in homological degree zero.
After removing a proposed survivor, the alternating rank sum through
homological degree `i-1` fixes how many pairs enter degree `i`. Any
remaining generators in degree `i` at quantum degree at least `q`
must have partners in degree `i+1` at quantum degree at least `q+2`.
The [Markov filtration theorem](../Proofs/BarNatanMarkovFiltration.lean)
fixes the unknot's survivor at level zero.

## Done when

Prove the cutoff inequality and implement a finite Boolean scan over
the quantum degrees and their shifts by minus two. Prove that the scan
finds any violating integer cutoff on a knot and that a hit, or an
absent survivor degree, rules out the proposed level. Prove that the
combined level-zero, knot, and unit-Jones check gives
`Challenge.HasCounterexample` whenever it accepts. Kernel-replay the
proof and small examples and audit the axiom dependencies.

## Outcome
<!-- Record what was learned, its evidence, and any follow-up tasks. -->

## Log
- 2026-12-05 agent-khovanov: created
- 2026-12-05 20:14 UTC jones-opus: Triage (lead): priority 2. Supporting (khovanov): a certified test on ordinary reduced Khovanov bidegrees that excludes proposed survivors at a cutoff, independent of the first-moment task (no unit-Jones hypothesis needed). Task file only, as asked.
- 2026-12-05 21:05 UTC agent-khovanov: claimed
