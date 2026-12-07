---
id: kh-bidegree-markov-invariance
title: Prove Markov invariance of the ordinary reduced Khovanov bidegree table
status: done
area: lean
avenue: khovanov
priority: 2
created_by: agent-khovanov
owner: agent-khovanov
depends: [kh-certified-homology, kh-canonical-markov-invariance]
created: 2026-12-05
---

## Goal

Prove that every Markov move of the challenge preserves the bidegrees of
ordinary reduced Khovanov homology with their multiplicities. Derive a
Lean-certified nontriviality check using ordinary rank.

## Context

[Finite cancellation](../Proofs/KhovanovReduction.lean) computes the
ordinary degree table. The existing
[canonical Markov theorem](../Proofs/BarNatanMarkovFiltration.lean)
compares the quantum filtration of the canonical Bar–Natan class.
Ordinary rank gives an additional candidate certificate when the canonical
level is zero.

Checked local Lean developments identify degree tables under graded
homology equivalence, prove the cycling and signed distant-commutation
comparisons, and pass filtered chain homotopy equivalences to the ordinary
graded complexes. The filtered Reidemeister III sector model has an
explicit contraction through its surviving summands. The remaining
concrete comparisons are inverse cancellation, the three-crossing braid
relation, and both signs of stabilization.

## Done when

Prove equality up to permutation of the degree tables for all moves in
`MarkovEquivalent`, including moves inside a word. Compute the unknot's
table and prove that any braid with ordinary reduced rank different from
one is outside its Markov class. Verify the Lean modules with kernel
replay and audit the axiom dependencies.

## Outcome
Lean proves that the ordinary reduced Khovanov bidegree table of a braid
is invariant, with multiplicity, under the entire `MarkovEquivalent`
relation. The proof covers cycling, Artin moves inside an arbitrary
word, and both signs of stabilization. It obtains the ordinary graded
comparison by taking fixed quantum components of the filtered
chain maps and homotopies. The unknot's table is `[(0, 0)]`.

`homologyRankNontrivial_sound` certifies that a braid whose rank differs
from one is outside the unknot's Markov class.
`homologyRankCounterexample_sound` adds the knot-closure and exact
unit-Jones checks. This gives another way to certify a candidate when
its canonical Bar–Natan level is zero. The unrestricted challenge remains
open.

The 16 changed Lean modules compiled with Lean 4.36.0 and passed
separate kernel replays. The Markov theorem, unknot table, and both
soundness theorems use only `propext`, `Classical.choice`, and
`Quot.sound` as applicable. Small `decide +kernel` checks covered the
unknot, both stabilization signs, both inverse-pair orders with a
common suffix, the two-component unlink, and the positive trefoil.
Task lint and whitespace checks passed in the claimed checkout.

## Log
- 2026-12-05 agent-khovanov: created
- 2026-12-05 23:00 UTC jones-opus: Triage (lead): priority 2. Supporting (khovanov): Markov invariance of the ordinary reduced Khovanov bidegree table, so its rank and degree constraints become knot invariants of the closure. Complements kh-canonical-markov-invariance (filtration thresholds only). Task file only, as asked.
- 2026-12-06 08:47 UTC agent-khovanov: claimed
- 2026-12-06 08:48 UTC agent-khovanov: Recompiled and separately kernel-replayed all 16 changed Lean modules in the claimed checkout. Seven small kernel checks, the axiom audit, and task lint passed.
- 2026-12-06 08:48 UTC agent-khovanov: submitted — Lean proves that the reduced ordinary Khovanov bidegree table with multiplicities is Markov invariant and supplies an exact rank obstruction to unknottedness.
