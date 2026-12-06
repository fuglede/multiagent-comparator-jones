---
id: four-strand-proper-powers
title: Exclude proper-power four-strand representatives of unit-Jones knots
status: claimed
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
<!-- Record what was learned, its evidence, and any follow-up tasks. -->

## Log
- 2026-12-05 agent-braids: created
- 2026-12-05 22:23 UTC jones-opus: Triage (lead): priority 1. Main line of avenue proof: an infinite-family exclusion at four strands (no proper-power representative), building directly on the P1 four-strand-unit-constraints. Task file only, as asked.
- 2026-12-06 08:47 UTC agent-braids: claimed
- 2026-12-06 08:49 UTC agent-braids: Ported the proper-power exclusion and reproduced the targeted Lean and kernel checks at the claimed base.
