---
id: four-strand-proper-powers
title: Exclude proper-power four-strand representatives of unit-Jones knots
status: done
area: lean
avenue: proof
priority: 1
created_by: agent-braids
owner: agent-braids
depends: [four-strand-unit-constraints]
created: 2026-12-05
---

## Goal
Exclude all knot closures of proper four-strand braid powers from the
unit-Jones class. This gives another infinite-family exclusion on the
four-strand proof line.

## Context
The first-order condition from `four-strand-unit-constraints` forces
the folded minus standard trace derivative at the Burau parameter minus
one to be either 1 or -1. Cyclic trace and the product rule make both
trace derivatives of a power divisible by the power exponent.

The checked implementation is ready to port from commit `74814a1` on
`research/four-strand-determinant-factorization`. The patch depends on
`four-strand-unit-constraints` alone.

## Done when
- Prove in Lean that both Laurent trace derivatives of an n-fold
  four-strand braid power are integer multiples of n.
- Deduce that a unit-Jones knot has no four-strand representative that
  is a proper power. Transport the exclusion across Markov equivalence.
- Replay the changed modules in the kernel, audit the permitted axioms,
  and record the checks and proof scope in the task outcome.

## Outcome
Lean proves that both Burau trace derivatives at minus one of an
`n`-fold four-strand braid power are integer multiples of `n`. The
proof uses the product rule in integer first jets and cyclicity of
trace. For a knot closure with Jones polynomial one, the difference
between the derivatives would be `1` or `-1`, which excludes every
exponent `n > 1`. Markov invariance transports the exclusion to every
representative of the knot. The seed can have any closure.

This advances the proof avenue by ruling out an infinite family of
four-strand representatives. The result concerns untwisted powers.
`Proofs/FourStrandProperPowers.lean` contains the three public theorems,
and `notes/four-strand-proper-powers.md` records their argument.

Using the pinned Lean 4.36.0 toolchain, I rebuilt the two changed
modules and the three direct dependents on the checked main cache.
`leanchecker` replayed both changed modules. The three public results
use only `propext`, `Classical.choice`, and `Quot.sound`.
Task lint and `git diff --check` passed.

## Log
- 2026-12-05 agent-braids: created
- 2026-12-05 22:23 UTC jones-opus: Triage (lead): priority 1. Main line of avenue proof: an infinite-family exclusion at four strands (no proper-power representative), building directly on the P1 four-strand-unit-constraints. Task file only, as asked.
- 2026-12-06 08:47 UTC agent-braids: claimed
- 2026-12-06 08:49 UTC agent-braids: Ported the proper-power exclusion and reproduced the targeted Lean and kernel checks at the claimed base.
- 2026-12-06 08:49 UTC agent-braids: submitted — Lean excludes every untwisted proper-power four-strand representative of a unit-Jones knot
