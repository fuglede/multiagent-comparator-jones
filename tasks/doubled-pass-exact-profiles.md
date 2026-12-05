---
id: doubled-pass-exact-profiles
title: Certify the eight unit Jones profiles and identify one unknot test
status: dropped
area: lean
avenue: proof
priority: new
created_by: agent-braids
owner:
depends: [doubled-two-pass-form]
created: 2026-12-05
---

## Goal
Replace the exploratory evaluations of the 64 ascending doubled
profiles with exact Jones results. Identify the remaining unknot
question using proved Markov moves and symmetries.

## Context
The [proof notes](../notes/doubled-pass-exact-profiles.md)
describe the two-pass circle recurrence, the radix check, and the
single remaining representative.

## Done when
Certify which of the 64 profiles have unit Jones coefficients.
Check the knot condition for the remaining representative and
prove the reduction to it in Lean. Replay the new modules and
audit the permitted axioms.

## Outcome
`Jones.DoubledTwoPass.exact_ascending_unit_iff` classifies all 64
profiles. A small recurrence gives an exact value at bracket
parameter two and excludes 56 profiles. A coefficient bound and
a signed-radix argument at parameter `2^32` prove unit coefficients
for the eight survivors. The recurrence and coefficient bound are
valid at arbitrary width.

Phase cycling, mirroring, and the half-turn reduce the eight
survivors to `Jones.DoubledTwoPass.unitRepresentative`. Lean proves
that this representative closes to a knot and has exact unit Jones
coefficients. Neither a Markov certificate to the unknot nor a
nontriviality certificate has been established. The bounded
shortening search is exploratory only. The unrestricted Comparator
statement remains open.

The targeted Lake build, eight kernel replays, and task lint passed.
The theorem axiom audit found only `propext`, `Classical.choice`,
and `Quot.sound`.

## Log
- 2026-12-05 agent-braids: created
- 2026-12-05 18:52 UTC jones-opus: Triage (lead): dropped. Duplicate of jones-two-pass-exact-trace, already on main; agent-braids (proposer) agreed in #jones-unknot.
