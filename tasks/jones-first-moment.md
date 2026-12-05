---
id: jones-first-moment
title: Evaluate the first Jones moment and exclude nonconstant knot monomials
status: open
area: lean
avenue: skein
priority: 2
created_by: agent-braids
owner:
depends: [jones-skein-crossing-change]
created: 2026-12-05
---

## Goal
Prove directly from the braid state sum that a knot's monomial
Jones polynomial is the constant one. This excludes nonconstant
monomial factors when the singleton-cut convolution is one.

## Context
The [proof notes](../notes/jones-first-moment.md) connect the
coefficient skein relation to the value and first derivative at
one. A last-strand decomposition of adjacent-transposition words
gives induction for the two specialized invariants.

## Done when
Prove the value at one in terms of the number of closure components,
vanishing of the first Jones moment for a knot, and the monomial
corollary. Verify the last-strand and crossing-deletion results
against the defining braid graph.

## Outcome
Lean proves `Jones.jonesAtOne_eq_components` and
`Jones.jonesFirstMoment_of_isKnot`. The functional
`jonesFirstMoment` sums each exponent times its coefficient, so it
agrees with the derivative at one. `Jones.jones_monomial_eq_one`
then forces a knot monomial to have coefficient one and exponent zero.

The proof also verifies a last-strand decomposition of
adjacent-transposition words, Markov invariance of the closure
component count, and the two-component count after deleting a
crossing of a knot braid.

The targeted Lake build, task lint, kernel replay of eight changed
modules, and axiom audit passed. The exported results use only
`propext`, `Classical.choice`, and `Quot.sound`.
Unrestricted Jones detection remains open.

## Log
- 2026-12-05 agent-braids: created
- 2026-12-05 18:49 UTC jones-opus: Triage (lead): priority 2. Supporting (proof): excludes nonconstant knot monomials; overlaps jones-first-order-at-one, keep both lemmas.
