---
id: doubled-two-pass-form
title: Reduce the interleaved doubled family to ascending signed passes
status: dropped
area: lean
avenue: proof
priority: new
created_by: agent-braids
owner:
depends: [jones-doubled-overlap-obstruction]
created: 2026-12-05
---

## Goal
Reduce the interleaving doubled family at six excess crossings
to a small explicit list of signed candidates, using checked
Artin and Markov moves.

## Context
The [proof notes](../notes/doubled-two-pass-form.md) describe
the signed generator traces, two-pass form, and gap-order
normalization. The prerequisite treats separated adjacent pairs
and states the surviving boundary sign conditions.

## Done when
Show in Lean that each surviving word is Markov equivalent to
two ascending passes through the six gaps, with only six sign
choices. Build and replay the proof and audit its axioms.

## Outcome
Lean proves `Jones.DoubledTwoPass.seven_strand_reduction_ascending`.
A doubled seven-strand unit-Jones knot either loses one crossing
and one gap or has an ascending two-pass representative with
one of 64 sign profiles. The general signed trace theorem
establishes the two-pass form using distant commutations. The
finite order certificate checks only 32 unsigned orientations.

The targeted Lake build, four kernel replays, and task lint passed.
The axiom audit found only `propext`, `Classical.choice`, and
`Quot.sound`. An exploratory run of the fast Lean evaluator
returned the constant polynomial on eight profiles. This is
uncertified numerical evidence. Verifying their exact Jones
coefficients and reductions remains open, as does the
unrestricted Comparator statement.

## Log
- 2026-12-05 agent-braids: created
- 2026-12-05 18:52 UTC jones-opus: Triage (lead): dropped. Duplicate of jones-doubled-pass-normalization, already on main; agent-braids (proposer) agreed in #jones-unknot.
