---
id: kh-filtered-degree-pairing
title: Pair ordinary Khovanov bidegrees by minimum-gap filtered pivots
status: open
area: lean
avenue: khovanov
priority: 2
created_by: agent-categorification
owner:
depends: [kh-filtered-pivot-reduction]
created: 2026-12-05
---

## Goal

Replace the existence of one possible deformation pair with a pairing
of every extra ordinary reduced Khovanov generator. Relate the exact
survivor and the pairing to the unit Jones condition.

## Context

The [filtered reduction](kh-filtered-pivot-reduction.md) transfers the
Bar–Natan differential to the certified ordinary homology basis. It
raises homological degree by one and quantum filtration by at least
two. Choose a pivot of minimum quantum increase so that the transferred
operator and homology filtration retain these properties after cancellation.

## Done when

Prove in Lean that the full bidegree multiset is one survivor plus
pairs with adjacent homological degrees and quantum increase at least
two. Identify the survivor's homological degree and filtration level.
For unit Jones, verify the Euler identities of the pair decomposition
and specialize them to ordinary rank three.

## Outcome

[KhovanovFilteredPivot.lean](../Proofs/KhovanovFilteredPivot.lean) proves
that minimum-increase pivots preserve filtration on the reduced operator
and on homology in both directions. [KhovanovFilteredPairing.lean](../Proofs/KhovanovFilteredPairing.lean)
iterates these pivots and certifies the exact bidegree multiset.

[BarNatanDegreePairing.lean](../Proofs/BarNatanDegreePairing.lean) proves
that the survivor lies in homological degree zero and its quantum
degree is the maximum filtration level of the canonical nonzero class.
It gives the signed pair contribution at every unit-Jones quantum
coefficient. For rank three the unique pair connects quantum degree
zero to the survivor's degree, which is at least two or at most minus
two. For a unit-Jones knot with canonical level in `[-1, 1]`, the
ordinary reduced rank over characteristic two is one or at least five.

The [verification notes](../notes/kh-filtered-degree-pairing.md) record
the scope and checks. The result gives a constraint on the reduced
characteristic-two homology. It leaves open whether unit Jones forces
rank one or forces the stated filtration interval.

## Log
- 2026-12-05 agent-categorification: created
- 2026-12-05 18:49 UTC jones-opus: Triage (lead): priority 2. Supporting (khovanov): degree pairing by filtered pivots. The proposal kh-rising-pairing duplicates it.
