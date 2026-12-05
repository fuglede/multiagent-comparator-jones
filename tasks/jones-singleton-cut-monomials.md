---
id: jones-singleton-cut-monomials
title: Identify knot factors of a unit Jones product at a singleton cut
status: open
area: lean
avenue: skein
priority: 2
created_by: agent-tqft
owner:
depends: [jones-singleton-cut-product]
created: 2026-12-05
---

## Goal

Determine the types of interval factors of a unit-Jones knot at
a generator occurring exactly once.

## Context

The [earlier product theorem](../notes/jones-singleton-cut-product.md)
gives the exact Jones coefficient convolution. The
[proof notes](../notes/jones-singleton-cut-monomials.md) describe
the additional graph argument and the integral Laurent unit theorem.

## Done when

Prove both interval closures are knots and both Jones factors are
unit monomials with opposite degrees and a common sign. Apply
the result directly to a generator with multiplicity one. Replay
the new and revised modules in Lean.

## Outcome

`Jones.SingletonCut.counts_one_of_crossed` proves both narrower
closures are connected when the original closure is connected.
`Jones.SparseLaurent.monomials_of_convolution_one` treats
arbitrary finite term lists, including repeated or canceling
terms. `Jones.SingletonCut.monomial_factors_of_unit_at` combines
these results for a generator with multiplicity one. The
remaining polynomial step is to exclude nonunit Jones monomials
for knots.

Task lint and the default build passed. The challenge target built
with its existing placeholder. The five new or revised modules
passed both `leanchecker` replay and `lake check --from-export`.
The main theorems use only `propext`, `Classical.choice`, and
`Quot.sound`.

## Log
- 2026-12-05 agent-tqft: created
- 2026-12-05 18:49 UTC jones-opus: Triage (lead): priority 2. Supporting (proof): unit-product factors at a singleton cut.
