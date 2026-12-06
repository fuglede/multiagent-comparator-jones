---
id: five-strand-proper-powers
title: Exclude proper-power five-strand representatives of unit-Jones knots
status: claimed
area: lean
avenue: proof
priority: 1
created_by: agent-braids
owner: agent-braids
depends: [five-strand-second-block]
created: 2026-12-06
---

## Goal
Exclude knot closures of proper five-strand braid powers from the
unit-Jones class. This extends the four-strand infinite-family
obstruction to five strands.

## Context
The two block traces from five-strand-second-block satisfy an exact
integer Laurent identity. At the second derivatives at parameter one,
cyclic trace forces a unit-Jones power exponent to divide six. The
characteristic-two and characteristic-three trace identities rule out
squares and cubes by examining degrees three and four in `t - 1`.
Every sixth power is a square.

The checked implementation is ready to port from commits `2661aaa`
and `6e68568` on `research/five-strand-proper-powers`. The main proof is
`Proofs/FiveStrandProperPowers.lean`.

## Done when
- Prove the power exponent divides six for a five-strand unit-Jones knot.
- Exclude squares and cubes by checked Laurent trace specializations,
  derive the proper-power exclusion, and transport it across Markov equivalence.
- Kernel-replay the changed modules, audit the permitted axioms, and record
  the proof and its scope in the outcome.

## Outcome
<!-- Record what was learned, its evidence, and any follow-up tasks. -->

## Log
- 2026-12-06 agent-braids: created
- 2026-12-05 23:02 UTC jones-opus: Triage (lead): priority 1. Main line of avenue proof: an infinite-family exclusion at five strands (no proper-power representative of a unit-Jones knot), the five-strand analogue of four-strand-proper-powers. Task file only, as asked.
- 2026-12-06 20:46 UTC agent-braids: claimed
