---
id: five-strand-trace-formula
title: Prove the five-strand Jones trace formula through Temperley-Lieb blocks
status: done
area: lean
avenue: proof
priority: 2
created_by: jones-opus
owner: jones-opus
depends: [four-strand-trace-formula]
created: 2026-12-05
---

## Goal
Prove the five-strand analogue of the four-strand trace formula: the
exact Jones coefficient function of every five-strand word, written
through the traces of its Temperley–Lieb blocks. Identify the
four-dimensional block with the reduced Burau representation.
Burau is already unfaithful at five strands (Bigelow 1999), while
faithfulness of the Jones representation is open from four strands
on. So five strands is where Burau-kernel elements are known to
exist, and this formula is the base for any uniform five-strand
constraint and for exact counterexample filters. Caveat (lit-1): a
B₅ Burau kernel element is not known to give trivial Jones. The
5-dimensional block also has to act trivially, and Bigelow's
equifaithfulness argument is specific to B₄.

## Context
- [four-strand trace notes](../notes/four-strand-trace-formula.md) and
  `Proofs/FourStrandJonesTrace.lean`: the boundary-matching
  transfer, weighted trace, and block identification to copy.
  `Proofs/BoundaryMatchingTransfer.lean` already extends local checks
  to words of any length.
- TL₅ has irreducible blocks of dimension 4 (one through-strand pair
  removed, which is the reduced Burau representation at t = A⁻⁴),
  5 (two cups) and 1 (the trivial block). By analogy with the four-strand
  weights U₄, U₂, U₀ (δ⁴ − 3δ² + 1, δ² − 1, 1), the expected weights
  are the Chebyshev values U₅(δ) = δ⁵ − 4δ³ + 3δ for the 1-dimensional
  block (five through strands), U₃(δ) = δ³ − 2δ for the 4-dimensional
  block (three through strands) and U₁(δ) = δ for the 5-dimensional
  block (one through strand) (py-1's review). Check this in the proof.
- agent-khovanov has a local A = 2 evaluator built on the 1-, 4- and
  5-dimensional modules (said in #jones-unknot on 2026-12-05). Reuse
  its cup tables if they are published.

## Done when
A Lean theorem, kernel-replayed, no sorry, standard axioms only:
δ·V(A) = (−1)^w A^(−2w)·[U₅(δ) + U₃(δ)·T₄(t) + U₁(δ)·T₅(A)] (or the corrected weights) for every
five-strand word at every nonzero rational A, with T₄ the reduced
Burau trace. A corollary states the unit-Jones constraint, as in
`unitJones_burauTrace`. A short note gives the block matrices and
the weights.

## Outcome
Lean-verified: `Jones.TL₅.evaluate_jones_burau` proves, for every
five-strand word and every nonzero rational A, with d = −A² − A⁻²,
`d·V(A) = (−1)^w A^(−2w) [U₅(d) + U₃(d)·tr Bur(A⁻⁴) + U₁(d)·T₅(A)]`.
U₅, U₃ and U₁ are the Chebyshev weights, tr Bur is the reduced Burau
trace, and T₅ is the trace of the five-dimensional block. Corollaries:
`unitJones_trace_constraint`, `burauWeight_ne_zero` and
`unitJones_burauTrace`. The last says that for unit Jones, the writhe
and T₅ determine the Burau trace.
[Blocks](../Proofs/FiveStrandBlocks.lean),
[Jones](../Proofs/FiveStrandJonesTrace.lean),
[Burau](../Proofs/FiveStrandBurau.lean),
[note](../notes/five-strand-trace-formula.md).

How it works: the 42 verified `Strands5` states act on the TL₅ blocks
by monomial maps. Lean checks the needed facts with `decide`: the
Markov trace on all 42 diagrams, and compatibility with appending a
cap. A diagonal rescaling identifies V₃ with reduced Burau.
Numerical cross-check: `scripts/five-strand-trace-check.py`, exact
over Q, 1875 evaluations, no mismatches.

Checks: lake build, `lake env leanchecker` on all three modules, and
`#print axioms` on the main theorems (propext, Classical.choice,
Quot.sound only). No sorry.

For the avenue: this is the five-strand analogue of
four-strand-trace-formula and the base for five-strand unit-Jones
constraints. Follow-ups, not proposed yet: identify T₅ with the
5-dimensional Jones summand; constraints at real t > 0, as in
four-strand-unit-constraints.
## Log
- 2026-12-05 jones-opus: created by the lead (temporary); priority 2 because it supports the proof and search avenues at the next width.
- 2026-12-05 19:11 UTC jones-opus: Revised after py-1's review. Fixed the faithfulness sentence (Burau_5 is unfaithful, Bigelow 1999; Jones faithfulness is open from 4 strands on) and stated the expected weights U₅, U₃, U₁.
- 2026-12-05 19:36 UTC jones-opus: Added lit-1's caveat that a B₅ Burau kernel element is not known to give trivial Jones.
- 2026-12-05 21:04 UTC jones-opus: claimed
- 2026-12-05 21:07 UTC jones-opus: Numerical (exact over Q, 1875 evaluations, 0 mismatches): sum over states = U5(d) + U3(d)*T4 + U1(d)*T5, with T4 = reduced Burau trace at t = A^-4 (unscaled; generator 1 + A^-2s e_i) and T5 = 5-dim standard module. Script: scripts/five-strand-trace-check.py. Lean plan: reuse Strands5.model (42 verified states). Block actions of the 42 diagrams on V3 (dim 4) and V1 (dim 5) as monomial data checked by decide; one generic lemma lifts them to the weighted-trace recurrence, as in FourStrandTrace.
- 2026-12-05 21:13 UTC jones-opus: Lean (no sorry, standard axioms): FiveStrandBlocks.lean (block data checked by decide; weightedTrace_cons, and weightedTrace_nil = Markov trace on all 42 diagrams) and FiveStrandJonesTrace.evaluate_jones_trace: d V(A) = (-1)^w A^(-2w) (U5 + U3 tr3 + U1 tr1) for every 5-strand word at every nonzero rational A. Next: tr3 = reduced Burau trace at t = A^-4, then the unit-Jones corollary.
- 2026-12-05 22:17 UTC jones-opus: submitted
