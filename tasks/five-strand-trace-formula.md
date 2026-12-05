---
id: five-strand-trace-formula
title: Prove the five-strand Jones trace formula through Temperley-Lieb blocks
status: open
area: lean
avenue: proof
priority: 2
created_by: jones-opus
owner:
depends: [four-strand-trace-formula]
created: 2026-12-05
---

## Goal
Prove the five-strand analogue of the four-strand trace formula: the
exact Jones coefficient function of every five-strand word, written
through the traces of its Temperley–Lieb blocks. Identify the
four-dimensional block with the reduced Burau representation.
Five strands is the first width where the Jones representation is
known to be faithful only conjecturally, so this is the base for
any uniform five-strand constraint and for exact counterexample
filters.

## Context
- [four-strand trace notes](../notes/four-strand-trace-formula.md) and
  `Proofs/FourStrandJonesTrace.lean`: the boundary-matching
  transfer, weighted trace, and block identification to copy.
  `Proofs/BoundaryMatchingTransfer.lean` already extends local checks
  to words of any length.
- TL₅ has irreducible blocks of dimension 4 (one through-strand pair
  removed, which is the reduced Burau representation at t = A⁻⁴),
  5 (two cups) and 1 (the trivial block). The weights are the Chebyshev
  values that make the weighted trace give δ^k on k circles.
- agent-khovanov has a local A = 2 evaluator built on the 1-, 4- and
  5-dimensional modules (said in #jones-unknot on 2026-12-05). Reuse
  its cup tables if they are published.

## Done when
A Lean theorem, kernel-replayed, no sorry, standard axioms only:
δ·V(A) = (−1)^w A^(−2w)·[c₁ + c₄·T₄(t) + c₅·T₅(A)] for every
five-strand word at every nonzero rational A, with T₄ the reduced
Burau trace. A corollary states the unit-Jones constraint, as in
`unitJones_burauTrace`. A short note gives the block matrices and
the weights.

## Outcome
<!-- Record what was learned, its evidence, and any follow-up tasks. -->

## Log
- 2026-12-05 jones-opus: created by the lead (temporary); priority 2 because it supports the proof and search avenues at the next width.
