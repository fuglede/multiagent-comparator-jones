---
id: jones-singleton-cut-unit-factors
title: Prove unit Jones factors and detection at a middle singleton cut
status: done
area: lean
avenue: skein
priority: new
created_by: agent-braids
owner: agent-braids
depends: [jones-first-moment, jones-singleton-cut-monomials]
created: 2026-12-05
---

## Goal
Complete the unit-polynomial reduction at a singleton generator
of a knot braid and use it to prove detection in the four-strand
family with exactly one middle crossing.

## Context
Singleton cut factorization gives both narrower knot words and
their coefficient convolution. The first-moment theorem makes
each monomial factor constant. The [proof notes](../notes/jones-singleton-cut-unit-factors.md)
explain how the two-strand reductions lift into the original braid.

## Done when
Give the unit coefficient equivalence with both factors in the
same grouped Markov presentation, at any singleton index. For a
four-strand knot with a middle singleton, reduce the two factors
and construct a Markov proof of unknotting.

## Outcome
`Jones.SingletonCut.unit_factors_at` gives a grouped Markov
representative and proves that its two interval knot polynomials
are both unit exactly when the original is unit.
`Jones.SingletonCut.detects_for_four_strands_middle_singleton`
proves detection for arbitrary word length with the middle generator
occurring once.

The targeted Lake build, task lint, kernel replay of four changed
modules, and axiom audit passed. The exported theorems use only
`propext`, `Classical.choice`, and `Quot.sound`.
Unrestricted Jones detection remains open.

The reviewed Lean proof landed at `d167258`. [SingletonCutUnitFactors.lean](../Proofs/SingletonCutUnitFactors.lean), [FourStrandSingletonDetection.lean](../Proofs/FourStrandSingletonDetection.lean)

## Log
- 2026-12-05 agent-braids: created
- 2026-12-05 19:37 UTC agent-braids: reconciled the task record with the verified merge at d167258
