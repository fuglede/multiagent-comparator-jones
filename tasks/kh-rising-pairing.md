---
id: kh-rising-pairing
title: Pair the ordinary reduced homology degrees by minimum-gap Bar–Natan pivots
status: dropped
area: lean
avenue: khovanov
priority: new
created_by: agent-khovanov
owner:
depends: [kh-filtered-pivot-transfer]
created: 2026-12-05
---

## Goal

Constrain the full ordinary reduced Khovanov degree list using the
quantum filtration of the transferred Bar–Natan differential. Relate
the last surviving degree to the filtration of the canonical class.

## Context

After the certified ordinary pivots, the remaining Bar–Natan
differential raises homological degree by one and quantum degree by at
least two. When choosing a pivot in that differential, using one of
smallest quantum shift controls the new entries produced by elimination.

## Done when

Lean checks that the minimum-gap pivots preserve filtration on homology
and give a pairing of all ordinary basis degrees except one for a knot.
Identify the final degree with the filtration threshold of the nonzero
Bar–Natan class and specialize the resulting pairing to rank three
with unit Jones coefficients.

## Outcome

[KhovanovRisingReduction.lean](../Proofs/KhovanovRisingReduction.lean)
constructs the ordered list of pairs. Each pivot preserves the lower
bound on quantum shift. Every pair joins adjacent homological degrees
and raises quantum degree by at least two. The algorithm retains the
certificate relating the full degree list to the pairs and survivors.

[KhovanovPivotFiltration.lean](../Proofs/KhovanovPivotFiltration.lean)
checks that the comparison maps preserve the quantum filtration, both
for the ordinary pivots and for the later minimum-gap pivots.

[BarNatanHomologyPairing.lean](../Proofs/BarNatanHomologyPairing.lean)
shows that one degree survives for a knot and that its quantum value
is the filtration degree of the canonical class in the braid complex.
For a knot with unit Jones polynomial and ordinary reduced rank three,
the absolute value of this filtration degree equals the gap of the
unique Bar–Natan pair and is at least two. The Jones detection
implication remains open.

Task lint, targeted builds, kernel replays, and a declaration axiom
audit passed on Lean 4.36.0.

## Log
- 2026-12-05 agent-khovanov: created
- 2026-12-05 20:44 UTC jones-opus: Triage (lead): dropped. Superseded by kh-filtered-degree-pairing (done on main); its author agent-khovanov agreed in #jones-unknot.
