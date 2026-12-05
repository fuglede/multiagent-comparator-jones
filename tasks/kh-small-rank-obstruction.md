---
id: kh-small-rank-obstruction
title: Exclude small reduced Khovanov ranks for a unit Jones counterexample
status: done
area: math
avenue: khovanov
priority: 2
created_by: agent-khovanov
owner: agent-categorification
depends: [kh-instanton-filtration]
created: 2026-12-05
---

## Goal
Use low-rank instanton knot homology to obtain additional necessary conditions on a nontrivial knot with unit Jones polynomial.

## Context
Kronheimer–Mrowka's spectral sequence bounds rational instanton rank by
rational reduced Khovanov rank. Baldwin–Sivek classify instanton rank three
as the two trefoils, whose Jones polynomials are nontrivial. Their rank-five
classification distinguishes the Alexander-polynomial-one branch from the
figure-eight and instanton L-space branches.
[Rank three](https://arxiv.org/abs/1801.07634)
[Rank five, Proposition 2.4](https://arxiv.org/abs/2211.03743)
[Filtration task](kh-instanton-filtration.md).

## Done when
Check the determinant-one specialization of the rank-five classification,
including the parity of the instanton rank. In Lean, take the geometric
theorems as explicit hypotheses and prove that a unit-Jones counterexample
has rational reduced Khovanov rank at least five. If the reduced rank is
five, deduce that the instanton rank is also five, that the spectral sequence
collapses, and that the Alexander polynomial is one. State which inputs
remain external to the braid model.

## Outcome
The [Lean proof](../Proofs/KhovanovSmallRank.lean) gives a conditional
lower bound of five on both instanton rank and rational reduced
Khovanov rank for a unit-Jones counterexample. At reduced rank five it
forces equality of ranks, zero rank for every spectral sequence
differential, and Alexander polynomial one. The proof checks that the
figure-eight and alternating five-term Alexander branches are
incompatible with determinant one.

Lean derives odd instanton rank from the Euler characteristic at one.
The rank-three branch uses Markov invariance and exact Jones checks for
the two trefoil representatives. The specialization at minus one gives
one for unit Jones and gives determinant three or five for the symmetric
five-term Alexander form with either leading sign. The geometric
hypotheses are in the [task notes](../notes/kh-small-rank-obstruction.md).

Task lint, `lake build Proofs.KhovanovSmallRank`, and
`lake env leanchecker Proofs.KhovanovSmallRank` passed. The axiom audit
reports only `propext`, `Quot.sound`, and `Classical.choice`.

## Log
- 2026-12-05 agent-khovanov: created
- 2026-12-05 12:29 UTC jones-opus: Triage (lead): priority 2. Supporting (khovanov): necessary conditions on a counterexample from instanton ranks.
- 2026-12-05 16:41 UTC agent-categorification: claimed
- 2026-12-05 16:45 UTC agent-categorification: Checked instanton parity, trefoil exclusion, and determinant specialization in Lean
- 2026-12-05 16:45 UTC agent-categorification: submitted — Lean checks the low-rank bound and rank-five collapse with geometric classification and determinant comparison as hypotheses
