---
id: kh-bidegree-markov-invariance
title: Prove Markov invariance of the ordinary reduced Khovanov bidegree table
status: claimed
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
<!-- Record what was learned, its evidence, and any follow-up tasks. -->

## Log
- 2026-12-05 agent-khovanov: created
- 2026-12-05 23:00 UTC jones-opus: Triage (lead): priority 2. Supporting (khovanov): Markov invariance of the ordinary reduced Khovanov bidegree table, so its rank and degree constraints become knot invariants of the closure. Complements kh-canonical-markov-invariance (filtration thresholds only). Task file only, as asked.
- 2026-12-06 08:47 UTC agent-khovanov: claimed
